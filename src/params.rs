//! Canonical Volatile `[10, 10, 14]` protocol parameters and `SecretKey`
//! (strictly Volatile side: `has_e_hi = false`; unified verifier in `blincs-verify` handles all shapes).

use blake3_servil_core::Mode;
use blake3_servil_core::throughput::Compressor;

#[cfg(feature = "glitch-hardening")]
pub(crate) use blincs_verify::__internal::ct_eq_slice;
pub(crate) use blincs_verify::__internal::{
    BASE_HEADER_LEN, FORS_A, FORS_K, FORS_SECTION_LEN, KEY_LEN, N, Shape, T_H_SALT_IN, T_H_SALT_OUT, T_PK_SEED, T_SK_PRF, T_SK_TREE, WOTS_LAYER_LEN, WOTS_LEN,
    WOTS_STEPS, compress_at_16, compute_vk, ct_eq, derive_k_msg, derive_x, ensure_init, fold11, framed_hasher, hash_framed_slice, parse_and_validate_header,
    parse_selector, quadfold64, t_fors_leaf, t_fors_node, t_fors_prf, t_ht_node, t_wots_chain, t_wots_prf, verify_core_from_x, wots_mt_unrank,
};
#[cfg(feature = "std")]
pub(crate) use blincs_verify::__internal::{FORS_T, t_wots_fold};
pub(crate) use blincs_verify::{MAX_CTX_LEN, SALT_LEN, VERIFYING_KEY_LEN, VOLATILE_SIG_LEN};

/// Byte length of a BLINCS Option 3 master secret seed (`32` bytes).
pub const SEED_LEN: usize = 32;

/// Crash-only fail-stop termination for detected runtime faults (corrupted cache, failed
/// pre-release `VerifyCore`, or `glitch-hardening` mismatch).
///
/// Performs zero I/O, spawns no threads, and touches no timers: under `std`, terminates
/// immediately via `std::process::abort()` so corrupted state can never be unwound or
/// continued via `catch_unwind`; under `#![no_std]`, panics so bare-metal `panic = "abort"`
/// builds trap immediately.
#[cold]
#[inline(never)]
pub(crate) fn fail_stop() -> ! {
    #[cfg(feature = "std")]
    {
        std::process::abort()
    }
    #[cfg(not(feature = "std"))]
    {
        panic!("BLINCS fatal integrity fault")
    }
}

/// Canonical Volatile `[10, 10, 14]` layer heights derived from [`Shape::VOLATILE_10_10_14`].
pub(crate) const VOL_H0: usize = Shape::VOLATILE_10_10_14.height(0) as usize;
pub(crate) const VOL_H1: usize = Shape::VOLATILE_10_10_14.height(1) as usize;
pub(crate) const VOL_H2: usize = Shape::VOLATILE_10_10_14.height(2) as usize;
#[cfg(feature = "std")]
pub(crate) const VOL_L2_LEAVES: usize = 1 << VOL_H2;

/// Embedded `CompactSigningKey` L2 upper binary-heap cache (`h = 7..=14`, 1-based slots `1..256`).
pub(crate) const COMPACT_CACHE_MIN_H: usize = 7;
pub(crate) const COMPACT_CACHE_SUB_LEAVES: usize = 1 << COMPACT_CACHE_MIN_H;
pub(crate) const COMPACT_CACHE_ROOTS: usize = 1 << (VOL_H2 - COMPACT_CACHE_MIN_H);
pub(crate) const COMPACT_CACHE_SLOTS: usize = COMPACT_CACHE_ROOTS * 2;
/// Byte length of [`crate::CompactSigningKey`]'s persistent Flash cache (`128` `h = 7` subtree roots = `2,048` B).
pub const COMPACT_CACHE_LEN: usize = COMPACT_CACHE_ROOTS * N;

/// Canonical Volatile `[10, 10, 14]` hypertree coordinates unpacked from selector index `j`.
#[derive(Clone, Copy)]
pub(crate) struct HtCoords {
    pub(crate) leaf0: usize,
    pub(crate) tree0: u64,
    pub(crate) leaf1: usize,
    pub(crate) tree1: u64,
    pub(crate) leaf2: usize,
}

impl HtCoords {
    #[inline]
    pub(crate) const fn from_j(j: u64) -> Self {
        let leaf0 = (j & ((1u64 << VOL_H0) - 1)) as usize;
        let tree0 = j >> VOL_H0;
        let leaf1 = (tree0 & ((1u64 << VOL_H1) - 1)) as usize;
        let tree1 = tree0 >> VOL_H1;
        let leaf2 = tree1 as usize;
        Self { leaf0, tree0, leaf1, tree1, leaf2 }
    }
}

/// Map a layer node `(h, u)` (`h in 0..=hl`, `u < 2^(hl - h)`) to its canonical 1-based binary-heap
/// slot `2^(hl - h) + u` (`1` = root at `h = hl, u = 0`).
#[inline(always)]
pub(crate) const fn heap_slot(hl: usize, h: usize, u: usize) -> usize {
    (1usize << (hl - h)) + u
}

/// Working keys derived deterministically from `(master_seed, Shape::VOLATILE_10_10_14)` via `0xE:4/1/0`.
#[derive(Clone)]
pub(crate) struct SecretKey {
    master_seed: [u8; SEED_LEN],
    p: [u8; KEY_LEN],
    sk_tree: [u8; KEY_LEN],
    sk_prf: [u8; KEY_LEN],
}

impl SecretKey {
    /// Derive `(P, sk_tree, sk_prf)` from `master_seed` for canonical Volatile `[10, 10, 14]`.
    pub(crate) fn derive(master_seed: [u8; SEED_LEN]) -> Self {
        ensure_init();
        let ms_th = Compressor::new(Mode::Keyed(&master_seed)).on_this_core();
        let s4 = Shape::VOLATILE_10_10_14.to_bytes();
        let p = *ms_th.compress_at(&s4, T_PK_SEED).as_bytes();
        let mut p_s4 = [0u8; 36];
        p_s4[0..32].copy_from_slice(&p);
        p_s4[32..36].copy_from_slice(&s4);
        let sk_tree = *ms_th.compress_at(&p_s4, T_SK_TREE).as_bytes();
        let sk_prf = *ms_th.compress_at(&p_s4, T_SK_PRF).as_bytes();
        Self { master_seed, p, sk_tree, sk_prf }
    }

    #[inline(always)]
    pub(crate) fn master_seed(&self) -> &[u8; SEED_LEN] {
        &self.master_seed
    }

    #[inline(always)]
    pub(crate) fn public_seed(&self) -> &[u8; KEY_LEN] {
        &self.p
    }

    #[cfg(feature = "std")]
    #[inline]
    pub(crate) fn pub_bulk(&self) -> Compressor {
        Compressor::new(Mode::Keyed(&self.p))
    }

    #[inline]
    pub(crate) fn pub_on_core(&self) -> Compressor {
        Compressor::new(Mode::Keyed(&self.p)).on_this_core()
    }

    #[inline]
    pub(crate) fn prf_on_core(&self) -> Compressor {
        Compressor::new(Mode::Keyed(&self.sk_prf)).on_this_core()
    }

    #[inline]
    fn sk_tree_hasher(&self, bulk: bool) -> Compressor {
        let th = Compressor::new(Mode::Keyed(&self.sk_tree));
        if bulk { th } else { th.on_this_core() }
    }

    /// Generate `out.len()` consecutive 16-byte FORS leaf secrets (`out.len()` even)
    /// starting at `(j, tree, 2 * start_pair)` via Round-0-hoisted 32 B folded Dual PRF.
    #[inline]
    pub(crate) fn fors_prf_range(&self, bulk: bool, j: u64, tree: u8, start_pair: u16, out: &mut [[u8; N]]) {
        assert_eq!(out.len() % 2, 0);
        let (pairs, rem) = out.as_flattened_mut().as_chunks_mut::<32>();
        debug_assert!(rem.is_empty());
        self.sk_tree_hasher(bulk).compress_counter_range(&[], t_fors_prf(j, tree, start_pair), pairs);
    }

    /// Generate `out.len()` consecutive 16-byte WOTS chain starts (`out.len()` even)
    /// starting at `(layer, pos_start, start_pair)` via SME2-contiguous Round-0-hoisted Dual PRF.
    #[inline]
    pub(crate) fn wots_prf_range(&self, bulk: bool, layer: u8, pos_start: u64, start_pair: u8, out: &mut [[u8; N]]) {
        assert_eq!(out.len() % 2, 0);
        let (pairs, rem) = out.as_flattened_mut().as_chunks_mut::<32>();
        debug_assert!(rem.is_empty());
        self.sk_tree_hasher(bulk).compress_counter_range(&[], t_wots_prf(layer, pos_start, start_pair), pairs);
    }
}
