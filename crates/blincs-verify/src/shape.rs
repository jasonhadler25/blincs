//! Pure-geometry Option 3 `shape4` header and SME2-Contiguous Design X counter tweaks (`8 <= H <= 46`).

/// Internal node byte width (`128` bits).
pub const N: usize = 16;
/// 256-bit key / seed / salt byte width.
pub const KEY_LEN: usize = 32;
/// 256-bit per-signature salt `R` byte width.
pub const SALT_LEN: usize = 32;
/// 24-byte hashed verifying key width (`H_VK` = `BLAKE3("BLINCS-VK-v1" || P || root || shape4)[0..24]`).
pub const VERIFYING_KEY_LEN: usize = 24;
/// Canonical lowercase unpadded RFC 4648 Base32 text length for a 24-byte `VerifyingKey`.
pub const VERIFYING_KEY_BASE32_LEN: usize = 39;
/// Maximum allowed context string length (`0..=255` bytes).
pub const MAX_CTX_LEN: usize = 255;

/// Unified binary FORS tree count (`k = 11`).
pub const FORS_K: usize = 11;
/// Unified binary FORS tree height (`a = 12`, `2^12 = 4,096` leaves per tree).
pub const FORS_A: usize = 12;
/// Leaves per FORS tree (`4,096`).
pub const FORS_T: usize = 1 << FORS_A;
/// Total wire bytes of the level-major FORS section (`11 * (1 + 12) * 16 = 2,288` B).
pub const FORS_SECTION_LEN: usize = FORS_K * (1 + FORS_A) * N;

/// WOTS-MT maximum steps per chain (`w - 1 = 4`, Winternitz `w = 5`).
pub const WOTS_STEPS: u8 = 4;
/// WOTS-MT chain count (`L = 64`).
pub const WOTS_LEN: usize = 64;
/// WOTS-MT exact fixed verifier step sum (`S = 89`).
pub const WOTS_VERIFY_SUM: u16 = 89;
/// Wire length of one WOTS-MT signature layer (`64 * 16 = 1,024` B).
pub const WOTS_LAYER_LEN: usize = WOTS_LEN * N;

/// Maximum hypertree layers (`d in 1..=4`).
pub const MAX_HT_LAYERS: usize = 4;
/// Maximum single hypertree layer height (`h_l in 1..=40`).
pub const MAX_LAYER_HEIGHT: u8 = 40;
/// Minimum total hypertree height (`H >= 8`).
pub const MIN_TOTAL_HEIGHT: u8 = 8;
/// Maximum total hypertree height (`H <= 46`).
pub const MAX_TOTAL_HEIGHT: u8 = 46;
/// Fixed signature header length (`shape4(4) || P(32) || R(32)` = `68` B).
pub const BASE_HEADER_LEN: usize = 68;
/// Canonical Volatile `[10, 10, 14]` signature wire length (`68 + 2288 + 3*1024 + 34*16 = 5,972` B).
pub const VOLATILE_SIG_LEN: usize = 5_972;

/// Domain prefix for the unkeyed 64-byte verifying-key commitment `H_VK`.
pub const VK_DOMAIN_PREFIX: &[u8; 12] = b"BLINCS-VK-v1";

/// Mask for the low 40 bits of a position or slot index in Design X tweaks.
pub const M40: u64 = (1u64 << 40) - 1;

/// Overflow six high bits `[45:40]` spilled into BLAKE3 counter bits `[63:58]` for `41 <= H <= 46`.
#[inline(always)]
pub const fn hi6(x: u64) -> u64 {
    (x >> 40) << 58
}

/// Design X `WOTS_CHAIN` tweak (`tag = 0`, `step in 0..=3`, stride-4 contiguous across `c` & `pos`).
#[inline(always)]
pub const fn t_wots_chain(layer: u8, pos: u64, chain: u8, step: u8) -> u64 {
    hi6(pos) | (1u64 << 54) | ((layer as u64) << 49) | ((pos & M40) << 8) | ((chain as u64) << 2) | (step as u64)
}

/// Design X `WOTS_PRF` tweak (`tag = 1`, `pair in 0..=31`, strictly contiguous across leaves).
#[inline(always)]
pub const fn t_wots_prf(layer: u8, pos: u64, pair: u8) -> u64 {
    hi6(pos) | (1u64 << 54) | (1u64 << 51) | ((layer as u64) << 49) | ((pos & M40) << 5) | (pair as u64)
}

/// Design X `WOTS_FOLD` (`QuadFold64`) tweak (`tag = 2`, `st in 0..=20`).
#[inline(always)]
pub const fn t_wots_fold(layer: u8, pos: u64, st: u8) -> u64 {
    hi6(pos) | (1u64 << 54) | (2u64 << 51) | ((layer as u64) << 49) | ((pos & M40) << 9) | (st as u64)
}

/// Design X `FORS_FOLD` (`Fold11`) tweak (`tag = 3`, `st in 0..=3`).
#[inline(always)]
pub const fn t_fors_fold(j: u64, st: u8) -> u64 {
    hi6(j) | (1u64 << 54) | (3u64 << 51) | ((j & M40) << 4) | (st as u64)
}

/// Design X `HT_NODE` binary-heap tweak (`tag = 4`, `h in 1..=hl`, `u < 2^(hl - h)`).
#[inline(always)]
pub const fn t_ht_node(layer: u8, tree: u64, hl: u8, h: u8, u: u64) -> u64 {
    let q = (tree << hl) | ((1u64 << (hl - h)) + u);
    hi6(q) | (1u64 << 54) | (4u64 << 51) | ((layer as u64) << 40) | (q & M40)
}

/// Design X KDF / message-framing tweak (`tag = 5`, `dom in {0x1, 0x2, 0x3, 0xC, 0xE}`).
#[inline(always)]
pub const fn t_kdf(dom: u8, tag: u64) -> u64 {
    (1u64 << 54) | (5u64 << 51) | ((dom as u64) << 47) | tag
}

/// Design X FORS tweak (`role = 1` PRF, `role = 2` LEAF, `role = 3` NODE).
#[inline(always)]
pub const fn t_fors(role: u8, j: u64, tree: u8, low12: u16) -> u64 {
    hi6(j) | ((role as u64) << 56) | ((j & M40) << 16) | ((tree as u64) << 12) | (low12 as u64)
}

/// Design X `FORS_PRF` (`role = 1`, `pair in 0..=2047`).
#[inline(always)]
pub const fn t_fors_prf(j: u64, tree: u8, pair: u16) -> u64 {
    t_fors(1, j, tree, pair)
}

/// Design X `FORS_LEAF` (`role = 2`, `leaf in 0..=4095`).
#[inline(always)]
pub const fn t_fors_leaf(j: u64, tree: u8, leaf: u16) -> u64 {
    t_fors(2, j, tree, leaf)
}

/// Design X `FORS_NODE` (`role = 3`, binary heap index `2^(12 - h) + u`, `h in 1..=12`).
#[inline(always)]
pub const fn t_fors_node(j: u64, tree: u8, h: u8, u: u16) -> u64 {
    t_fors(3, j, tree, (1u16 << (FORS_A as u8 - h)) + u)
}

/// KDF / message-hash constants.
pub const T_H_MSG_X: u64 = t_kdf(0x1, 0);
pub const T_H_SALT_OUT: u64 = t_kdf(0x2, 0);
pub const T_H_SALT_IN: u64 = t_kdf(0x3, 0);
pub const T_K_MSG: u64 = t_kdf(0xC, 0);
pub const T_SK_PRF: u64 = t_kdf(0xE, 0);
pub const T_SK_TREE: u64 = t_kdf(0xE, 1);
pub const T_PK_SEED: u64 = t_kdf(0xE, 4);

/// Error returned when decoding or constructing an invalid Option 3 `shape4` header.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum InvalidShape {
    /// Version bits `[31:27]` are not `1`.
    UnsupportedVersion(u8),
    /// Layer count `d` is outside `1..=4` or inactive height slots are non-zero.
    InvalidLayers,
    /// A layer height is `0` or exceeds `MAX_LAYER_HEIGHT` (`40`).
    InvalidLayerHeight,
    /// Total height `H = sum(h_l)` is outside `8..=46`.
    InvalidTotalHeight(u8),
    /// Reserved bit 26 of `shape4` is non-zero.
    ReservedBits,
}

impl core::fmt::Display for InvalidShape {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            Self::UnsupportedVersion(v) => write!(f, "unsupported BLINCS shape4 version {v} (expected 1)"),
            Self::InvalidLayers => f.write_str("invalid BLINCS hypertree layer count or nonzero trailing height"),
            Self::InvalidLayerHeight => f.write_str("BLINCS layer height must be in 1..=40"),
            Self::InvalidTotalHeight(h) => write!(f, "BLINCS total height {h} outside 8..=46"),
            Self::ReservedBits => f.write_str("BLINCS shape4 reserved bit 26 must be zero"),
        }
    }
}

impl core::error::Error for InvalidShape {}

/// Validated pure-geometry Option 3 hypertree descriptor (`shape4`, 4 bytes little-endian).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Shape {
    raw: [u8; 4],
    d: u8,
    heights: [u8; MAX_HT_LAYERS],
    total_height: u8,
}

impl Shape {
    /// Canonical Volatile stateless profile: `[10, 10, 14]` (`H = 34`,
    /// `shape4 = 2a8a0308`, `5,972`-byte signature, `515` short-message Verify calls).
    pub const VOLATILE_10_10_14: Self = Self::pack_const(&[10, 10, 14]);

    /// Const constructor for compile-time validated shapes (panics on invalid geometry).
    pub const fn pack_const(heights: &[u8]) -> Self {
        match Self::new(heights) {
            Ok(s) => s,
            Err(_) => panic!("invalid BLINCS shape4 geometry"),
        }
    }

    /// Shared validation for `Shape::new` and `Shape::from_bytes`.
    const fn validate_parts(raw: [u8; 4], d: u8, h_arr: [u8; MAX_HT_LAYERS]) -> Result<Self, InvalidShape> {
        let mut total: u16 = 0;
        let mut i = 0usize;
        while i < MAX_HT_LAYERS {
            if i < d as usize {
                if h_arr[i] == 0 || h_arr[i] > MAX_LAYER_HEIGHT {
                    return Err(InvalidShape::InvalidLayerHeight);
                }
                total += h_arr[i] as u16;
            } else if h_arr[i] != 0 {
                return Err(InvalidShape::InvalidLayers);
            }
            i += 1;
        }
        if total < MIN_TOTAL_HEIGHT as u16 || total > MAX_TOTAL_HEIGHT as u16 {
            return Err(InvalidShape::InvalidTotalHeight(total as u8));
        }
        Ok(Self { raw, d, heights: h_arr, total_height: total as u8 })
    }

    /// Construct and validate a pure-geometry Option 3 `Shape`.
    pub const fn new(heights: &[u8]) -> Result<Self, InvalidShape> {
        if heights.is_empty() || heights.len() > MAX_HT_LAYERS {
            return Err(InvalidShape::InvalidLayers);
        }
        let d = heights.len() as u8;
        let mut h_arr = [0u8; MAX_HT_LAYERS];
        let mut i = 0;
        while i < heights.len() {
            h_arr[i] = heights[i];
            i += 1;
        }
        let v: u32 =
            (1u32 << 27) | ((h_arr[3] as u32) << 20) | ((h_arr[2] as u32) << 14) | ((h_arr[1] as u32) << 8) | ((h_arr[0] as u32) << 2) | ((d - 1) as u32);
        Self::validate_parts(v.to_le_bytes(), d, h_arr)
    }

    /// Decode and strictly validate a 4-byte little-endian `shape4` header.
    #[inline]
    pub const fn from_bytes(raw: [u8; 4]) -> Result<Self, InvalidShape> {
        let v = u32::from_le_bytes(raw);
        let ver = ((v >> 27) & 0x1f) as u8;
        if ver != 1 {
            return Err(InvalidShape::UnsupportedVersion(ver));
        }
        if ((v >> 26) & 1) != 0 {
            return Err(InvalidShape::ReservedBits);
        }
        let d = ((v & 3) + 1) as u8;
        let h_arr = [((v >> 2) & 0x3f) as u8, ((v >> 8) & 0x3f) as u8, ((v >> 14) & 0x3f) as u8, ((v >> 20) & 0x3f) as u8];
        Self::validate_parts(raw, d, h_arr)
    }

    /// Canonical 4-byte little-endian wire encoding of `shape4`.
    #[inline(always)]
    pub const fn to_bytes(self) -> [u8; 4] {
        self.raw
    }

    /// Number of hypertree layers `d in 1..=4`.
    #[inline(always)]
    pub const fn layers(self) -> usize {
        self.d as usize
    }

    /// Height of layer `l` (`0` for `l >= d`).
    #[inline(always)]
    pub const fn height(self, layer: usize) -> u8 {
        if layer < self.d as usize { self.heights[layer] } else { 0 }
    }

    /// All 4 height slots (trailing inactive slots are `0`).
    #[inline(always)]
    pub const fn heights_raw(self) -> [u8; MAX_HT_LAYERS] {
        self.heights
    }

    /// Total hypertree height `H = sum(h_l)` (`8..=46`).
    #[inline(always)]
    pub const fn total_height(self) -> u8 {
        self.total_height
    }

    /// Fixed wire header byte length (`68` B: `shape4(4) || P(32) || R(32)`).
    #[inline(always)]
    pub const fn header_len(self) -> usize {
        BASE_HEADER_LEN
    }

    /// Exact wire length in bytes of every valid signature for this shape.
    #[inline(always)]
    pub const fn sig_len(self) -> usize {
        BASE_HEADER_LEN + FORS_SECTION_LEN + (self.d as usize) * WOTS_LAYER_LEN + (self.total_height as usize) * N
    }
}

const _: () = {
    let v = Shape::VOLATILE_10_10_14;
    assert!(v.raw[0] == 0x2a && v.raw[1] == 0x8a && v.raw[2] == 0x03 && v.raw[3] == 0x08);
    assert!(v.sig_len() == VOLATILE_SIG_LEN && VOLATILE_SIG_LEN == 5_972);
    assert!(v.total_height() == 34 && v.header_len() == BASE_HEADER_LEN);
    // All H <= 40 tweaks stay strictly < 2^58 (100% compatible with stock BLAKE3 OutputReader::set_position).
    let max40 = M40;
    assert!(t_wots_chain(3, max40, 63, 3) < (1u64 << 58));
    assert!(t_wots_prf(3, max40, 31) < (1u64 << 58));
    assert!(t_wots_fold(3, max40, 20) < (1u64 << 58));
    assert!(t_fors_fold(max40, 3) < (1u64 << 58));
    assert!(t_ht_node(3, 0, 40, 1, (1u64 << 39) - 1) < (1u64 << 58));
    assert!(t_fors(3, max40, 10, 4095) < (1u64 << 58));
    assert!(T_H_MSG_X < (1u64 << 58) && T_K_MSG < (1u64 << 58) && T_PK_SEED < (1u64 << 58));
    // All structured domains stay >= 2^54 (disjoint from raw keyed_hash chunk counters c < 2^54).
    assert!(t_wots_chain(0, 0, 0, 0) >= (1u64 << 54));
    assert!(t_fors(1, 0, 0, 0) >= (1u64 << 54));
    // Verify exact tag separation in [57:51] across non-FORS domains and [57:56] across FORS domains.
    assert!(((t_wots_chain(0, 0, 0, 0) >> 51) & 0x7f) == 0b00_01000);
    assert!(((t_wots_prf(0, 0, 0) >> 51) & 0x7f) == 0b00_01001);
    assert!(((t_wots_fold(0, 0, 0) >> 51) & 0x7f) == 0b00_01010);
    assert!(((t_fors_fold(0, 0) >> 51) & 0x7f) == 0b00_01011);
    assert!(((t_ht_node(0, 0, 8, 8, 0) >> 51) & 0x7f) == 0b00_01100);
    assert!(((T_K_MSG >> 51) & 0x7f) == 0b00_01101);
    assert!(((t_fors(1, 0, 0, 0) >> 56) & 3) == 1);
    assert!(((t_fors(2, 0, 0, 0) >> 56) & 3) == 2);
    assert!(((t_fors(3, 0, 0, 0) >> 56) & 3) == 3);
};
