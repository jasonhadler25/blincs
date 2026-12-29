//! Zero-allocation `#![no_std]` Volatile signing key (`CompactSigningKey`) for canonical
//! `[10, 10, 14]` (`4 KiB` Flash top-tree cache `h = 7..=14`, `5,972`-byte signature, C1/C2/C3
//! integrity checks).
//!
//! Produces **bit-for-bit identical** verifying keys and signatures to host `SigningKey`.

use crate::content::{prepare_sign_slice, prepare_sign_stream};
use crate::few_time::fors_sign_compact;
use crate::one_time::{wots_pk_single, wots_sign_capture_single};
use crate::params::{
    COMPACT_CACHE_LEN, COMPACT_CACHE_MIN_H, COMPACT_CACHE_SLOTS, COMPACT_CACHE_SUB_LEAVES, FORS_SECTION_LEN, HtCoords, N, SALT_LEN, SEED_LEN, SecretKey, Shape,
    VERIFYING_KEY_LEN, VOL_H0, VOL_H1, VOL_H2, VOLATILE_SIG_LEN, WOTS_LAYER_LEN, compress_at_16, compute_vk, ct_eq, fail_stop, heap_slot, t_ht_node,
};
use crate::{SignError, VerifyingKey, assemble_and_verify_sig};
use blake3_servil_core::throughput::Compressor;
use core::fmt;

/// Error returned when reconstructing a [`CompactSigningKey`] from a seed and cached top-layer
/// Merkle nodes whose root commitment `H_VK` does not match the expected [`VerifyingKey`],
/// whose unused sentinel slot `cache[0]` is non-zero, or whose internal Merkle links
/// (`h = 8..=14`) do not authenticate up to `cache[1]`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct InvalidCompactCache;

impl fmt::Display for InvalidCompactCache {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("BLINCS compact cache failed integrity or root commitment check")
    }
}

impl core::error::Error for InvalidCompactCache {}

/// Complete height-`H` streaming binary Merkle tree reduction (`16 * H` B stack, zero heap),
/// consuming `2^H` leaves in batches of `BATCH` and returning the root only once every leaf has
/// been reduced (making incomplete or out-of-order tree roots unrepresentable).
pub(crate) fn reduce_merkle_tree_batched<const H: usize, const BATCH: usize>(
    pub_oc: &Compressor,
    mut next_batch: impl FnMut(usize) -> [[u8; N]; BATCH],
    parent_ctr: impl Fn(usize, usize) -> u64,
    mut on_node: impl FnMut(usize, usize, &[u8; N]),
) -> [u8; N] {
    const {
        assert!(H > 0, "Merkle tree height must be positive");
        assert!(BATCH > 0 && ((1usize << H) % BATCH == 0), "BATCH must divide 2^H");
    }
    let mut slots = [[0u8; N]; H];
    let mut root = [0u8; N];
    let mut pair = [0u8; 32];
    for q in 0..((1usize << H) / BATCH) {
        let leaves = next_batch(q);
        for (lane, mut node) in leaves.into_iter().enumerate() {
            let mut idx = q * BATCH + lane;
            for (h, slot) in slots.iter_mut().enumerate() {
                on_node(h, idx, &node);
                if (idx & 1) == 0 {
                    *slot = node;
                    break;
                }
                pair[..N].copy_from_slice(slot);
                pair[N..].copy_from_slice(&node);
                let parent_local = idx >> 1;
                let parent_h = h + 1;
                node = compress_at_16(pub_oc, &pair, parent_ctr(parent_h, parent_local));
                idx = parent_local;
                if parent_h == H {
                    on_node(parent_h, idx, &node);
                    root = node;
                }
            }
        }
    }
    root
}

/// Complete height-`H` streaming binary Merkle tree reduction consuming leaves one at a time.
#[inline]
fn reduce_merkle_tree<const H: usize>(
    pub_oc: &Compressor,
    mut next_leaf: impl FnMut(usize) -> [u8; N],
    parent_ctr: impl Fn(usize, usize) -> u64,
    on_node: impl FnMut(usize, usize, &[u8; N]),
) -> [u8; N] {
    reduce_merkle_tree_batched::<H, 1>(pub_oc, |leaf| [next_leaf(leaf)], parent_ctr, on_node)
}

/// Zero-allocation `#![no_std]` Volatile BLINCS signing key for canonical `[10, 10, 14]`
/// (`32 B` master seed + `4 KiB` Flash cache `h = 7..=14`, `0 B` heap, `0 B` lookup tables).
#[derive(Clone)]
pub struct CompactSigningKey {
    sk: SecretKey,
    vk: [u8; VERIFYING_KEY_LEN],
    cache: [[u8; N]; COMPACT_CACHE_SLOTS],
}

impl fmt::Debug for CompactSigningKey {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("CompactSigningKey").field("verifying_key", &self.verifying_key()).finish_non_exhaustive()
    }
}

impl CompactSigningKey {
    /// Generate a `CompactSigningKey` deterministically from a 32-byte `master_seed` (`[10, 10, 14]`),
    /// streaming all `16,384` top-layer leaves through a `14`-slot stack accumulator (`0 B` heap).
    pub fn from_seed(master_seed: &[u8; SEED_LEN]) -> Self {
        let sk = SecretKey::derive(*master_seed);
        let pub_oc = sk.pub_on_core();
        let mut cache = [[0u8; N]; COMPACT_CACHE_SLOTS];
        let root = reduce_merkle_tree::<VOL_H2>(
            &pub_oc,
            |leaf| wots_pk_single(&sk, &pub_oc, 2, leaf as u64),
            |h, u| t_ht_node(2, 0, VOL_H2 as u8, h as u8, u as u64),
            |h, u, node| {
                if h >= COMPACT_CACHE_MIN_H {
                    cache[heap_slot(VOL_H2, h, u)] = *node;
                }
            },
        );
        let vk = compute_vk(sk.public_seed(), &root, Shape::VOLATILE_10_10_14.to_bytes());
        Self { sk, vk, cache }
    }

    /// Reconstruct a `CompactSigningKey` from `(master_seed, verifying_key, cache_bytes)`,
    /// enforcing full boot-time cache integrity:
    /// - sentinel slot `cache[0] == [0; 16]`,
    /// - root commitment `H_VK(P, cache[1], shape4) == verifying_key` in constant time, and
    /// - all `127` internal Merkle parent links (`h = 8..=14`) committing every cached `h = 7`
    ///   subtree root (`cache[128..=255]`) up to `cache[1]`.
    pub fn from_seed_and_cache(
        master_seed: &[u8; SEED_LEN],
        verifying_key: VerifyingKey,
        cache_bytes: &[u8; COMPACT_CACHE_LEN],
    ) -> Result<Self, InvalidCompactCache> {
        let sk = SecretKey::derive(*master_seed);
        let mut cache = [[0u8; N]; COMPACT_CACHE_SLOTS];
        for (slot, chunk) in cache.iter_mut().zip(cache_bytes.chunks_exact(N)) {
            slot.copy_from_slice(chunk);
        }
        if !ct_eq(&cache[0], &[0u8; N]) {
            return Err(InvalidCompactCache);
        }
        let root = cache[1];
        let derived_vk = compute_vk(sk.public_seed(), &root, Shape::VOLATILE_10_10_14.to_bytes());
        if !ct_eq(&derived_vk, verifying_key.as_bytes()) {
            return Err(InvalidCompactCache);
        }
        let pub_oc = sk.pub_on_core();
        let mut pair = [0u8; 32];
        for h in (COMPACT_CACHE_MIN_H + 1)..=VOL_H2 {
            let count = 1usize << (VOL_H2 - h);
            for u in 0..count {
                let slot = heap_slot(VOL_H2, h, u);
                pair[..N].copy_from_slice(&cache[slot * 2]);
                pair[N..].copy_from_slice(&cache[slot * 2 + 1]);
                let parent = compress_at_16(&pub_oc, &pair, t_ht_node(2, 0, VOL_H2 as u8, h as u8, u as u64));
                if !ct_eq(&parent, &cache[slot]) {
                    return Err(InvalidCompactCache);
                }
            }
        }
        Ok(Self { sk, vk: derived_vk, cache })
    }

    /// Borrow the 32-byte `master_seed`.
    #[inline]
    pub fn seed(&self) -> &[u8; SEED_LEN] {
        self.sk.master_seed()
    }

    /// The 24-byte verifying key.
    #[inline]
    pub const fn verifying_key(&self) -> VerifyingKey {
        VerifyingKey::from_bytes(self.vk)
    }

    /// Export the 4 KiB top-layer cache (`h = 7..=14`, non-secret public Merkle nodes) for Flash storage.
    pub fn cache_bytes(&self) -> [u8; COMPACT_CACHE_LEN] {
        let mut out = [0u8; COMPACT_CACHE_LEN];
        for (dst, src) in out.chunks_exact_mut(N).zip(self.cache.iter()) {
            dst.copy_from_slice(src);
        }
        out
    }

    /// Sign `(ctx, message)` into caller-owned `out` (`5,972` B, `0 B` heap), enforcing mandatory
    /// pre-release `VerifyCore` (plus double execution under `glitch-hardening`).
    ///
    /// Panics if `ctx.len() > MAX_CTX_LEN` (`255`).
    ///
    /// Crash-only fail-stop: any detected `VerifyCore` or `glitch-hardening` fault aborts
    /// execution immediately (`std::process::abort()` under `std`, panic/trap under `#![no_std]`).
    /// Production callers should build with `panic = "abort"`, never wrap signing in
    /// `catch_unwind`, and treat `out` as unspecified if a call terminates abnormally.
    pub fn sign_into(&self, opt_rand: &[u8; SALT_LEN], ctx: &[u8], message: &[u8], out: &mut [u8; VOLATILE_SIG_LEN]) {
        let prep = prepare_sign_slice(&self.sk, &self.vk, opt_rand, ctx, message);
        self.assemble_and_verify(&prep.r, &prep.x, out);
    }

    /// Two-pass streaming sign into caller-owned `out` (`5,972` B, `0 B` heap).
    ///
    /// Shares the crash-only fail-stop contract of [`Self::sign_into`].
    pub fn sign_with_into<E>(
        &self,
        opt_rand: &[u8; SALT_LEN],
        ctx: &[u8],
        feed: impl FnMut(&mut dyn FnMut(&[u8])) -> Result<(), E>,
        out: &mut [u8; VOLATILE_SIG_LEN],
    ) -> Result<(), SignError<E>> {
        let prep = prepare_sign_stream(&self.sk, &self.vk, opt_rand, ctx, feed)?;
        self.assemble_and_verify(&prep.r, &prep.x, out);
        Ok(())
    }

    fn assemble_and_verify(&self, r: &[u8; SALT_LEN], x: &[u8; 32], out: &mut [u8; VOLATILE_SIG_LEN]) {
        assemble_and_verify_sig(&self.sk, &self.vk, r, x, out, |fors_idx, j, body| {
            let pub_oc = self.sk.pub_on_core();
            let mut off = 0;
            let fors_root = fors_sign_compact(&self.sk, &pub_oc, j, fors_idx, &mut body[off..off + FORS_SECTION_LEN]);
            off += FORS_SECTION_LEN;

            let coords = HtCoords::from_j(j);

            // Layer 0 (h = 10)
            let (wots0, auth0) = body[off..off + WOTS_LAYER_LEN + VOL_H0 * N].split_at_mut(WOTS_LAYER_LEN);
            let l0_root = self.sign_subtree_compact::<VOL_H0>(&pub_oc, 0, coords.tree0, VOL_H0 as u8, 0, coords.leaf0, &fors_root, wots0, auth0);
            off += WOTS_LAYER_LEN + VOL_H0 * N;

            // Layer 1 (h = 10)
            let (wots1, auth1) = body[off..off + WOTS_LAYER_LEN + VOL_H1 * N].split_at_mut(WOTS_LAYER_LEN);
            let l1_root = self.sign_subtree_compact::<VOL_H1>(&pub_oc, 1, coords.tree1, VOL_H1 as u8, 0, coords.leaf1, &l0_root, wots1, auth1);
            off += WOTS_LAYER_LEN + VOL_H1 * N;

            // Layer 2 (h = 14) using 4 KiB Flash cache (h = 7..=14): rebuild 128-leaf pruned subtree,
            // verify its root matches the cached h = 7 slot (zero extra hashes), and copy upper
            // authentication siblings; mandatory pre-release `VerifyCore` verifies the full path and
            // `H_VK` commitment before the signature can be released.
            let (wots2, auth2) = body[off..off + WOTS_LAYER_LEN + VOL_H2 * N].split_at_mut(WOTS_LAYER_LEN);
            let sub_idx = coords.leaf2 >> COMPACT_CACHE_MIN_H;
            let local_target = coords.leaf2 & (COMPACT_CACHE_SUB_LEAVES - 1);
            let sub_root = self.sign_subtree_compact::<COMPACT_CACHE_MIN_H>(&pub_oc, 2, 0, VOL_H2 as u8, sub_idx, local_target, &l1_root, wots2, auth2);
            let cached_sub = self.cache[heap_slot(VOL_H2, COMPACT_CACHE_MIN_H, sub_idx)];
            if !ct_eq(&sub_root, &cached_sub) {
                fail_stop();
            }
            let mut idx_up = sub_idx;
            for h in COMPACT_CACHE_MIN_H..VOL_H2 {
                let sib = self.cache[heap_slot(VOL_H2, h, idx_up ^ 1)];
                auth2[h * N..(h + 1) * N].copy_from_slice(&sib);
                idx_up >>= 1;
            }
        });
    }

    #[allow(clippy::too_many_arguments)]
    fn sign_subtree_compact<const SUB_H: usize>(
        &self,
        pub_oc: &Compressor,
        layer: u8,
        tree: u64,
        full_hl: u8,
        sub_idx: usize,
        local_target: usize,
        digest: &[u8; N],
        wots_out: &mut [u8],
        auth_out: &mut [u8],
    ) -> [u8; N] {
        let pos_base = (tree << full_hl) + ((sub_idx as u64) << SUB_H);
        reduce_merkle_tree::<SUB_H>(
            pub_oc,
            |local| {
                if local == local_target {
                    wots_sign_capture_single(&self.sk, pub_oc, layer, pos_base + local as u64, digest, wots_out)
                } else {
                    wots_pk_single(&self.sk, pub_oc, layer, pos_base + local as u64)
                }
            },
            |h, u_loc| t_ht_node(layer, tree, full_hl, h as u8, ((sub_idx << (SUB_H - h)) + u_loc) as u64),
            |h, u_loc, node| {
                if h < SUB_H && u_loc == ((local_target >> h) ^ 1) {
                    auth_out[h * N..(h + 1) * N].copy_from_slice(node);
                }
            },
        )
    }
}

#[cfg(all(test, feature = "std"))]
mod tests {
    use super::*;
    #[cfg(test)]
    use crate::params::parse_selector;
    use std::panic::{AssertUnwindSafe, catch_unwind};
    use std::process::Command;

    const ABORT_CHILD_ENV: &str = "BLINCS_TEST_ABORT_CHILD";

    #[test]
    #[ignore]
    fn child_cache_fault_aborts() {
        if std::env::var_os(ABORT_CHILD_ENV).is_none() {
            return;
        }
        let seed = [0x42u8; SEED_LEN];
        let opt_rand = [0x77u8; SALT_LEN];
        let ctx = b"vnext-canon";
        let msg = b"BLINCS vNext Option 3 Volatile [10,10,14] canonical KAT";
        let mut sk = CompactSigningKey::from_seed(&seed);
        let prep = prepare_sign_slice(&sk.sk, &sk.vk, &opt_rand, ctx, msg);
        let (_, j) = parse_selector(&prep.x, Shape::VOLATILE_10_10_14, 0);
        let leaf2 = (j >> (VOL_H0 + VOL_H1)) as usize;
        let sub_idx = leaf2 >> COMPACT_CACHE_MIN_H;
        // Corrupt the active h=7 pruned-subtree slot to trigger fail-stop abort.
        sk.cache[heap_slot(VOL_H2, COMPACT_CACHE_MIN_H, sub_idx)][0] ^= 0x80;
        let mut out = [0u8; VOLATILE_SIG_LEN];
        // Crash-only fail-stop must abort the process rather than unwinding into catch_unwind.
        let _ = catch_unwind(AssertUnwindSafe(|| {
            sk.sign_into(&opt_rand, ctx, msg, &mut out);
        }));
    }

    #[test]
    fn compact_cache_fault_aborts_without_unwinding() {
        let exe = std::env::current_exe().expect("test binary path");
        let output = Command::new(exe)
            .env(ABORT_CHILD_ENV, "1")
            .args(["--exact", "compact::tests::child_cache_fault_aborts", "--ignored", "--nocapture"])
            .output()
            .expect("spawn fail-stop child");
        assert!(!output.status.success(), "cache fault must abort the process rather than unwind into catch_unwind");
        #[cfg(unix)]
        {
            use std::os::unix::process::ExitStatusExt;
            assert_eq!(output.status.signal(), Some(6), "expected SIGABRT (6), got {:?}", output.status);
        }
        assert!(output.stderr.is_empty(), "crash-only fail-stop must perform zero stderr I/O, got: {:?}", String::from_utf8_lossy(&output.stderr));
    }
}
