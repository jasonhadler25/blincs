//! Steady-state heap allocation checks for host `SigningKey` and `quorum::verify_batch`.
//!
//! Uses a test-only counting `#[global_allocator]` to prove that after one warm-up call
//! (populating thread-local FORS and WOTS scratch buffers), signing performs zero internal
//! scratch allocations (allocating only the returned `Signature` buffer, even when
//! `glitch-hardening` is enabled) and `verify_batch` allocates nothing.
#![cfg(feature = "std")]
#![allow(unsafe_code)]

use blincs::{SigningKey, quorum::verify_batch};
use std::alloc::{GlobalAlloc, Layout, System};
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};

struct CountingAlloc;

static COUNTING: AtomicBool = AtomicBool::new(false);
static ALLOCS: AtomicUsize = AtomicUsize::new(0);

// Sound: delegates every allocation call directly to `std::alloc::System`.
unsafe impl GlobalAlloc for CountingAlloc {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        if COUNTING.load(Ordering::Relaxed) {
            ALLOCS.fetch_add(1, Ordering::Relaxed);
        }
        unsafe { System.alloc(layout) }
    }

    unsafe fn alloc_zeroed(&self, layout: Layout) -> *mut u8 {
        if COUNTING.load(Ordering::Relaxed) {
            ALLOCS.fetch_add(1, Ordering::Relaxed);
        }
        unsafe { System.alloc_zeroed(layout) }
    }

    unsafe fn realloc(&self, ptr: *mut u8, layout: Layout, new_size: usize) -> *mut u8 {
        if COUNTING.load(Ordering::Relaxed) {
            ALLOCS.fetch_add(1, Ordering::Relaxed);
        }
        unsafe { System.realloc(ptr, layout, new_size) }
    }

    unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
        unsafe { System.dealloc(ptr, layout) }
    }
}

#[global_allocator]
static GLOBAL: CountingAlloc = CountingAlloc;

fn count_allocs<R>(f: impl FnOnce() -> R) -> (usize, R) {
    ALLOCS.store(0, Ordering::SeqCst);
    COUNTING.store(true, Ordering::SeqCst);
    let out = f();
    COUNTING.store(false, Ordering::SeqCst);
    (ALLOCS.load(Ordering::SeqCst), out)
}

#[test]
fn steady_state_host_sign_and_verify_batch_allocate_no_internal_scratch() {
    blincs::initialize();
    let nonce = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap().as_nanos();
    let salt_path = std::env::temp_dir().join(format!("blincs-alloc-test-{}-{nonce}.salt", std::process::id()));
    blincs::Randomness::create(&salt_path).unwrap();
    let rng = blincs::Randomness::initialize(&salt_path).unwrap();
    let _ = std::fs::remove_file(&salt_path);

    let sk = SigningKey::from_seed(&[0x33u8; 32]);
    let mut ws = blincs::SigningWorkspace::new();
    let vk = sk.verifying_key();
    let ctx = b"alloc-check";
    let msg = b"steady state zero scratch heap churn";

    // Prime `Randomness`'s `std::sync::Mutex` once (on macOS `os_unfair_lock` is lazily boxed on
    // the first `.lock()`). Steady-state signing with a caller-owned `SigningWorkspace` must then
    // allocate only the returned `Signature(Box<[u8; VOLATILE_SIG_LEN]>)`.
    let warm = sk.sign(&mut ws, &rng, ctx, msg);
    assert!(vk.verify(ctx, msg, warm.as_bytes()).is_ok());

    let (sign_allocs, sig) = count_allocs(|| sk.sign(&mut ws, &rng, ctx, msg));
    assert_eq!(sign_allocs, 1, "steady-state sign must allocate only the returned Signature");
    assert!(vk.verify(ctx, msg, sig.as_bytes()).is_ok());

    // `verify_batch` across >16 signatures (both contiguous and non-contiguous interleaved keys)
    // must allocate zero heap memory.
    let items = [(vk, sig.as_bytes().as_slice()); 20];
    let (verify_allocs, res) = count_allocs(|| verify_batch(&items, ctx, msg));
    assert_eq!(res, Ok(()));
    assert_eq!(verify_allocs, 0, "verify_batch must perform zero heap allocations");

    let sk2 = SigningKey::from_seed(&[0x44u8; 32]);
    let vk2 = sk2.verifying_key();
    let sig2 = sk2.sign(&mut ws, &rng, ctx, msg);
    let mut interleaved = [(vk, sig.as_bytes().as_slice()); 20];
    for (i, slot) in interleaved.iter_mut().enumerate() {
        if i % 2 == 1 {
            *slot = (vk2, sig2.as_bytes().as_slice());
        }
    }
    let (interleaved_allocs, res2) = count_allocs(|| verify_batch(&interleaved, ctx, msg));
    assert_eq!(res2, Ok(()));
    assert_eq!(interleaved_allocs, 0, "non-contiguous verify_batch must perform zero heap allocations");
}
