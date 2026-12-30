//! Unified binary `FORS` (`F2(11 x 2^12)`: `k = 11` trees, height `a = 12`, `4,096` leaves/tree,
//! `45,056` leaves total, `2,288` B global level-major wire payload) + 4-call `Fold11` (`4+4+3->3->1`).

use crate::compact::reduce_merkle_tree_batched;
#[cfg(feature = "std")]
use crate::one_time::SigningWorkspace;
#[cfg(feature = "std")]
use crate::params::FORS_T;
use crate::params::{FORS_A, FORS_K, FORS_SECTION_LEN, N, SecretKey, fold11, t_fors_leaf, t_fors_node};
use blake3_servil_core::throughput::Compressor;

/// Parent height where host FORS switches from per-tree L2-hot waves to fused cross-tree SIMD waves
/// (`128` nodes/tree × `11` trees = `704 -> 352 -> 176 -> 88 -> 44 -> 22 -> 11` pairs).
#[cfg(feature = "std")]
const FORS_FUSED_FROM_HEIGHT: usize = 6;
#[cfg(feature = "std")]
const FORS_FUSED_WIDTH: usize = 1 << (FORS_A - FORS_FUSED_FROM_HEIGHT + 1);

/// Write one `N`-byte FORS wire slot in global level-major layout (`row = 0` for leaf secrets,
/// `row = h + 1` for height-`h` authentication siblings across `i in 0..FORS_K`).
#[inline(always)]
fn write_fors_slot(fors_out: &mut [u8], row: usize, tree: usize, node: &[u8; N]) {
    let off = (row * FORS_K + tree) * N;
    fors_out[off..off + N].copy_from_slice(node);
}

/// Host binary FORS signing over all `45,056` leaves, reusing caller-owned `SigningWorkspace`
/// buffers (`0` scratch allocations), writing the `2,288` B global level-major FORS wire section
/// into `fors_out`, and returning `val_0 = Fold11(roots)`.
#[cfg(feature = "std")]
pub(crate) fn fors_sign_host(sc: &mut SigningWorkspace, sk: &SecretKey, j: u64, fors_idx: &[u16; FORS_K], fors_out: &mut [u8]) -> [u8; N] {
    assert_eq!(fors_out.len(), FORS_SECTION_LEN);
    let pub_bulk = sk.pub_bulk();
    let pub_oc = sk.pub_on_core();
    let mut roots = [[0u8; N]; FORS_K];

    // Borrow non-overlapping views inside the single `SigningWorkspace::tile` pool:
    // `raw` (4096 <= 16384), `cur` (4096 <= 16384), `mid0` splits into `next` (2048) + `top_a` (1408 <= 2048),
    // `mid1` supplies `top_b` (704 <= 1024), and `ctrs` supplies `top_ctrs` (704 <= 4096).
    let raw = &mut sc.tile.raw[..FORS_T];
    let cur = &mut sc.tile.cur[..FORS_T];
    let (next, top_a_tail) = sc.tile.mid0.split_at_mut(FORS_T / 2);
    let top_a = &mut top_a_tail[..FORS_K * FORS_FUSED_WIDTH];
    let top_b = &mut sc.tile.mid1[..FORS_K * (FORS_FUSED_WIDTH / 2)];
    let top_ctrs = &mut sc.tile.ctrs[..FORS_K * (FORS_FUSED_WIDTH / 2)];

    // Phase 1: L2-hot per-tree PRF (2,048 pairs) + LEAF (4,096 leaves) + h = 1..FORS_FUSED_FROM_HEIGHT.
    for i in 0..FORS_K {
        let i_u8 = i as u8;
        let target = usize::from(fors_idx[i]);
        sk.fors_prf_range(true, j, i_u8, 0, raw);
        pub_bulk.compress_chains_16_strided_trunc16(raw, t_fors_leaf(j, i_u8, 0), 1, 1, cur);
        write_fors_slot(fors_out, 0, i, &raw[target]);

        let mut stride = FORS_T;
        let (mut src, mut dst): (&mut [[u8; N]], &mut [[u8; N]]) = (&mut cur[..], &mut next[..]);
        for h_parent in 1..FORS_FUSED_FROM_HEIGHT {
            let np = stride / 2;
            let shift = h_parent - 1;
            let sib_idx = (target >> shift) ^ 1;
            write_fors_slot(fors_out, h_parent, i, &src[sib_idx]);
            let (pairs, rem) = src[..stride].as_flattened().as_chunks::<32>();
            debug_assert!(rem.is_empty() && pairs.len() == np);
            pub_bulk.compress_many_32_sequential_trunc16(pairs, t_fors_node(j, i_u8, h_parent as u8, 0), &mut dst[..np]);
            core::mem::swap(&mut src, &mut dst);
            stride = np;
        }
        debug_assert_eq!(stride, FORS_FUSED_WIDTH);
        top_a[i * FORS_FUSED_WIDTH..(i + 1) * FORS_FUSED_WIDTH].copy_from_slice(&src[..FORS_FUSED_WIDTH]);
    }

    // Phase 2: Fused cross-tree SIMD waves across all 11 trees for h = FORS_FUSED_FROM_HEIGHT..=FORS_A
    // (704 -> 352 -> 176 -> 88 -> 44 -> 22 -> 11, every wave an exact multiple of 11).
    let mut per_tree = FORS_FUSED_WIDTH;
    let (mut src, mut dst): (&mut [[u8; N]], &mut [[u8; N]]) = (top_a, top_b);
    for h_parent in FORS_FUSED_FROM_HEIGHT..=FORS_A {
        let np = per_tree / 2;
        let shift = h_parent - 1;
        let mut k = 0usize;
        for i in 0..FORS_K {
            let target = usize::from(fors_idx[i]);
            let sib_idx = (target >> shift) ^ 1;
            write_fors_slot(fors_out, h_parent, i, &src[i * per_tree + sib_idx]);
            let base_ctr = t_fors_node(j, i as u8, h_parent as u8, 0);
            for u in 0..np {
                top_ctrs[k] = base_ctr + (u as u64);
                k += 1;
            }
        }
        let tot = FORS_K * np;
        let (pairs, rem) = src[..FORS_K * per_tree].as_flattened().as_chunks::<32>();
        debug_assert!(rem.is_empty() && pairs.len() == tot);
        let th = if tot >= 128 { &pub_bulk } else { &pub_oc };
        th.compress_many_at_trunc16(pairs, &top_ctrs[..tot], &mut dst[..tot]);
        core::mem::swap(&mut src, &mut dst);
        per_tree = np;
    }
    debug_assert_eq!(per_tree, 1);
    roots.copy_from_slice(&src[..FORS_K]);

    fold11(&pub_oc, j, &roots)
}

/// Zero-allocation `#![no_std]` binary FORS signer (`~400 B` stack): streams 4 leaves at a time
/// (`2 x 32 B` folded Dual PRF calls) through a complete height-`12` binary tree reduction,
/// producing bit-exact level-major `fors_out` (`2,288` B) and returning `val_0 = Fold11(roots)`.
pub(crate) fn fors_sign_compact(sk: &SecretKey, pub_oc: &Compressor, j: u64, fors_idx: &[u16; FORS_K], fors_out: &mut [u8]) -> [u8; N] {
    assert_eq!(fors_out.len(), FORS_SECTION_LEN);
    let mut roots = [[0u8; N]; FORS_K];
    let mut raw4 = [[0u8; N]; 4];
    let mut leaf4 = [[0u8; N]; 4];

    let (secrets_out, auth_out) = fors_out.split_at_mut(FORS_K * N);
    for i in 0..FORS_K {
        let i_u8 = i as u8;
        let target = usize::from(fors_idx[i]);
        roots[i] = reduce_merkle_tree_batched::<FORS_A, 4>(
            pub_oc,
            |q| {
                let base_leaf = q * 4;
                sk.fors_prf_range(false, j, i_u8, (q * 2) as u16, &mut raw4);
                pub_oc.compress_chains_16_strided_trunc16(&raw4, t_fors_leaf(j, i_u8, base_leaf as u16), 1, 1, &mut leaf4);
                if target >= base_leaf && target < base_leaf + 4 {
                    secrets_out[i * N..(i + 1) * N].copy_from_slice(&raw4[target - base_leaf]);
                }
                leaf4
            },
            |h, u| t_fors_node(j, i_u8, h as u8, u as u16),
            |h, u, node| {
                if h < FORS_A && u == ((target >> h) ^ 1) {
                    write_fors_slot(auth_out, h, i, node);
                }
            },
        );
    }

    fold11(pub_oc, j, &roots)
}
