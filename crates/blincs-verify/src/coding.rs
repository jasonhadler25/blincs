//! Zero-table WOTS-MT CNS unranking (`w=5, L=64, S=89`), byte-aligned Option 3 selector parsing,
//! and canonical 39-character lowercase RFC 4648 Base32 codec for 24-byte `VerifyingKey`.

use crate::shape::{FORS_K, N, Shape, VERIFYING_KEY_BASE32_LEN, VERIFYING_KEY_LEN, WOTS_LEN, WOTS_VERIFY_SUM};

/// Parse 32-byte digest `X` into 11 byte-aligned 12-bit FORS indices `x[0..11]` and the
/// hypertree slot `J in 0..2^H`.
#[inline]
pub fn parse_selector(x: &[u8; 32], shape: Shape) -> ([u16; FORS_K], u64) {
    let mut fors = [0u16; FORS_K];
    let mut i = 0usize;
    while i < FORS_K {
        let raw = u16::from_le_bytes([x[2 * i], x[2 * i + 1]]);
        fors[i] = raw & 0x0FFF;
        i += 1;
    }
    let raw_j = u64::from_le_bytes([x[24], x[25], x[26], x[27], x[28], x[29], x[30], x[31]]);
    let j = raw_j & ((1u64 << shape.total_height()) - 1);
    (fors, j)
}

/// Exact table-free binomial coefficient `C(x, m)` for `x <= 63` (all intermediates `< 2^62`).
#[inline]
const fn comb(x: u32, m: u32) -> u64 {
    if m > x {
        return 0;
    }
    let mp = if m < x - m { m } else { x - m };
    let mut res = 1u64;
    let mut i = 1u32;
    while i <= mp {
        res = (res * (x - mp + i) as u64) / (i as u64);
        i += 1;
    }
    res
}

/// Unrank `r < C(n, k)` into a strictly increasing `k`-subset of `0..n` in `out[..k]`.
#[inline]
fn unrank_comb(n: usize, k: usize, mut r: u64, out: &mut [u8]) {
    let mut top = (n - 1) as u32;
    let mut j = k;
    while j > 0 {
        j -= 1;
        let m = (j + 1) as u32;
        let mut x = top;
        let mut c = comb(x, m);
        while c > r {
            c = (c * (x - m) as u64) / (x as u64);
            x -= 1;
        }
        out[j] = x as u8;
        r -= c;
        if j > 0 {
            top = x - 1;
        }
    }
}

/// Decode a 16-byte digest into the exact constant-sum WOTS-MT digit vector `v[0..64]`
/// with multiplicities `(23, 14, 12, 9, 6)` and exact sum `89` (0 B ROM tables).
#[inline]
pub fn wots_mt_unrank(digest: &[u8; N]) -> [u8; WOTS_LEN] {
    let lo = u64::from_le_bytes([digest[0], digest[1], digest[2], digest[3], digest[4], digest[5], digest[6], digest[7]]);
    let hi = u64::from_le_bytes([digest[8], digest[9], digest[10], digest[11], digest[12], digest[13], digest[14], digest[15]]);
    let r0 = lo & ((1u64 << 57) - 1);
    let r1 = ((lo >> 57) | (hi << 7)) & ((1u64 << 35) - 1);
    let r2 = (hi >> 28) & ((1u64 << 24) - 1);
    let r3 = (hi >> 52) & ((1u64 << 12) - 1);

    let mut avail = [0u8; WOTS_LEN];
    let mut i = 0usize;
    while i < WOTS_LEN {
        avail[i] = i as u8;
        i += 1;
    }
    let mut avail_len = WOTS_LEN;
    let mut v = [4u8; WOTS_LEN];
    let mut pos = [0u8; 23];

    for (digit, (k, r)) in [(23usize, r0), (14, r1), (12, r2), (9, r3)].into_iter().enumerate() {
        unrank_comb(avail_len, k, r, &mut pos[..k]);
        // `pos[..k]` is strictly increasing, so we can mark and compact `avail` in one linear pass!
        let mut p_idx = 0usize;
        let mut write = 0usize;
        for read in 0..avail_len {
            if p_idx < k && read == pos[p_idx] as usize {
                v[avail[read] as usize] = digit as u8;
                p_idx += 1;
            } else {
                avail[write] = avail[read];
                write += 1;
            }
        }
        debug_assert_eq!(p_idx, k);
        debug_assert_eq!(write, avail_len - k);
        avail_len = write;
    }
    debug_assert_eq!(avail_len, 6);
    debug_assert_eq!(v.iter().map(|&d| u16::from(d)).sum::<u16>(), WOTS_VERIFY_SUM);
    v
}

/// Decode a 16-byte digest directly into the four non-zero WOTS-MT bucket chain-index lists
/// for lockstep SIMD verification (`v == 4`: 6 chains, `v == 3`: 9, `v == 2`: 12, `v == 1`: 14).
#[inline]
pub fn wots_mt_buckets(digest: &[u8; N]) -> ([u8; 6], [u8; 9], [u8; 12], [u8; 14]) {
    let v = wots_mt_unrank(digest);
    let mut b4 = [0u8; 6];
    let mut b3 = [0u8; 9];
    let mut b2 = [0u8; 12];
    let mut b1 = [0u8; 14];
    let (mut n4, mut n3, mut n2, mut n1) = (0usize, 0usize, 0usize, 0usize);
    for (c, &d) in v.iter().enumerate() {
        match d {
            4 => {
                b4[n4] = c as u8;
                n4 += 1;
            }
            3 => {
                b3[n3] = c as u8;
                n3 += 1;
            }
            2 => {
                b2[n2] = c as u8;
                n2 += 1;
            }
            1 => {
                b1[n1] = c as u8;
                n1 += 1;
            }
            _ => {}
        }
    }
    debug_assert!(n4 == 6 && n3 == 9 && n2 == 12 && n1 == 14);
    (b4, b3, b2, b1)
}

const B32_ALPHABET: &[u8; 32] = b"abcdefghijklmnopqrstuvwxyz234567";

/// Encode a 24-byte `VerifyingKey` into its canonical 39-character lowercase unpadded RFC 4648 Base32 string.
pub fn encode_base32_24(bytes: &[u8; VERIFYING_KEY_LEN]) -> [u8; VERIFYING_KEY_BASE32_LEN] {
    let mut out = [0u8; VERIFYING_KEY_BASE32_LEN];
    let mut bit_buf: u32 = 0;
    let mut bit_len: u32 = 0;
    let mut oi = 0usize;
    for &b in bytes {
        bit_buf = (bit_buf << 8) | u32::from(b);
        bit_len += 8;
        while bit_len >= 5 {
            bit_len -= 5;
            out[oi] = B32_ALPHABET[((bit_buf >> bit_len) & 0x1f) as usize];
            oi += 1;
        }
    }
    // 24 * 8 = 192 bits; 38 * 5 = 190 bits, leaving 2 trailing bits shifted left by 3.
    debug_assert_eq!(bit_len, 2);
    out[oi] = B32_ALPHABET[((bit_buf << 3) & 0x1f) as usize];
    debug_assert_eq!(oi + 1, VERIFYING_KEY_BASE32_LEN);
    out
}

/// Decode a strict 39-character lowercase unpadded RFC 4648 Base32 string into a 24-byte `VerifyingKey`,
/// rejecting uppercase characters, invalid symbols, wrong lengths, or non-zero trailing padding bits.
pub fn decode_base32_24(s: &str) -> Option<[u8; VERIFYING_KEY_LEN]> {
    let raw = s.as_bytes();
    if raw.len() != VERIFYING_KEY_BASE32_LEN {
        return None;
    }
    let mut out = [0u8; VERIFYING_KEY_LEN];
    let mut bit_buf: u32 = 0;
    let mut bit_len: u32 = 0;
    let mut oi = 0usize;
    for &ch in raw {
        let val: u32 = match ch {
            b'a'..=b'z' => u32::from(ch - b'a'),
            b'2'..=b'7' => u32::from(ch - b'2') + 26,
            _ => return None,
        };
        bit_buf = (bit_buf << 5) | val;
        bit_len += 5;
        if bit_len >= 8 {
            bit_len -= 8;
            out[oi] = (bit_buf >> bit_len) as u8;
            oi += 1;
        }
    }
    // 39 * 5 = 195 bits; 24 * 8 = 192 bits -> 3 canonical zero trailing bits must remain.
    debug_assert_eq!(bit_len, 3);
    debug_assert_eq!(oi, VERIFYING_KEY_LEN);
    if (bit_buf & 0x7) != 0 {
        return None;
    }
    Some(out)
}
