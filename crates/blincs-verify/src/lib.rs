//! Standalone `#![no_std]`, `#![forbid(unsafe_code)]`, zero-allocation, zero-table verifier
//! for BLINCS (Option 3 + Design X) signatures, plus generic weighted-threshold quorum and
//! batch verification ([`quorum`]).
//!
//! - **Verifying key ([`VerifyingKey`]):** 24 bytes
//!   (`BLAKE3("BLINCS-VK-v1" || P || root || shape4)[0..24]`), with canonical 39-character
//!   lowercase unpadded RFC 4648 Base32 encoding.
//! - **Unified wire verifier:** verifies every valid Option 3 + Design X signature across
//!   `1 <= d <= 4`, `1 <= h_l <= 40`, `8 <= H <= 46` (fixed `68 B` header; e.g., `[10, 10, 14]`
//!   at `5,972 B` / `515` Verify calls or `[8, 26]` at `4,948 B` / `405` Verify calls),
//!   with staged upfront header validation before hashing the message.
//! - **Context framing:** explicit `0..=255`-byte `ctx` framed as `0x00 || u8(|ctx|) || ctx || M`.
//!
//! # Contract
//!
//! - **Fail-closed & zero-allocation:** [`VerifyingKey::verify`], [`Verifier`], and
//!   [`quorum::verify_quorum_no_alloc`] perform zero heap allocations, use zero lookup tables, and
//!   return `Err(VerifyError)` on every malformed header, length mismatch, `ctx.len() > 255`, or
//!   invalid signature.
//! - **Caller obligations:** Obtain the expected [`VerifyingKey`] from an authenticated or pinned
//!   source, and keep per-key message lengths within `u64::MAX` bytes. Full operator obligations
//!   and the wire-format contract live in `SECURITY.md` and `README.md` in the repository root.
//! - **Internal details:** Private modules and error formatting strings are internal details.
//!
//! ```rust
//! use blincs_verify::quorum::{IndexedSignature, Threshold, WeightedKey, verify_quorum_no_alloc};
//! use blincs_verify::VerifyingKey;
//!
//! let vk: VerifyingKey = "uohv3ofcqfx4iv6yytddnopk3xnsgi5b7v6ppra".parse().unwrap();
//! assert_eq!(&vk.to_base32_bytes(), b"uohv3ofcqfx4iv6yytddnopk3xnsgi5b7v6ppra");
//! assert!(vk.verify(b"ctx", b"msg", &[0u8; 16]).is_err());
//!
//! let keys = [WeightedKey::new(vk, 100)];
//! let sigs = [IndexedSignature::new(0, &[0u8; 16])];
//! let mut seen = [false; 1];
//! let out = verify_quorum_no_alloc(&keys, &sigs, b"ctx", b"msg", Threshold::StrictTwoThirds, &mut seen).unwrap();
//! assert!(!out.accepted);
//! ```

#![cfg_attr(not(feature = "std"), no_std)]
#![forbid(unsafe_code)]

mod coding;
pub mod quorum;
mod shape;
mod verify_core;

use blake3_servil_core::Mode;
use blake3_servil_core::convenience::Hasher;
use blake3_servil_core::throughput::Compressor;
use core::fmt;
use core::str::FromStr;

pub use shape::{MAX_CTX_LEN, SALT_LEN, VERIFYING_KEY_BASE32_LEN, VERIFYING_KEY_LEN, VOLATILE_SIG_LEN};

/// Error returned when decoding an invalid 24-byte `VerifyingKey` or 39-char Base32 string.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct InvalidVerifyingKey;

impl fmt::Display for InvalidVerifyingKey {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("invalid BLINCS verifying key (expected 24 bytes or 39-char lowercase Base32)")
    }
}

impl core::error::Error for InvalidVerifyingKey {}

/// Error returned when BLINCS signature verification fails (always fail-closed).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum VerifyError {
    /// Context length exceeded `255` bytes.
    ContextTooLong,
    /// Signature header (`shape4` or byte length) is malformed.
    InvalidHeader,
    /// Reconstructed verifying-key commitment `H_VK` did not match `VerifyingKey`.
    InvalidSignature,
}

impl fmt::Display for VerifyError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::ContextTooLong => f.write_str("BLINCS context length exceeds 255 bytes"),
            Self::InvalidHeader => f.write_str("malformed BLINCS signature header or length"),
            Self::InvalidSignature => f.write_str("BLINCS signature verification failed"),
        }
    }
}

impl core::error::Error for VerifyError {}

/// A 24-byte BLINCS verifying key (`H_VK = BLAKE3("BLINCS-VK-v1" || P || root || shape4)[0..24]`).
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct VerifyingKey([u8; VERIFYING_KEY_LEN]);

impl VerifyingKey {
    /// Construct a `VerifyingKey` from its 24 raw commitment bytes.
    #[inline]
    pub const fn from_bytes(bytes: [u8; VERIFYING_KEY_LEN]) -> Self {
        Self(bytes)
    }

    /// Borrow the 24 raw commitment bytes.
    #[inline]
    pub const fn as_bytes(&self) -> &[u8; VERIFYING_KEY_LEN] {
        &self.0
    }

    /// Encode as canonical 39-character lowercase unpadded RFC 4648 Base32 ASCII bytes.
    #[inline]
    pub fn to_base32_bytes(&self) -> [u8; VERIFYING_KEY_BASE32_LEN] {
        coding::encode_base32_24(&self.0)
    }

    /// Decode a strict 39-character lowercase unpadded RFC 4648 Base32 string.
    #[inline]
    pub fn from_base32(s: &str) -> Result<Self, InvalidVerifyingKey> {
        coding::decode_base32_24(s).map(Self).ok_or(InvalidVerifyingKey)
    }

    /// Verify a BLINCS wire signature over `(ctx, message)` in one pass (zero heap allocation).
    pub fn verify(&self, ctx: &[u8], message: &[u8], signature: &[u8]) -> Result<(), VerifyError> {
        if ctx.len() > MAX_CTX_LEN {
            return Err(VerifyError::ContextTooLong);
        }
        let hdr = verify_core::parse_and_validate_header(signature).ok_or(VerifyError::InvalidHeader)?;
        verify_core::ensure_init();
        if verify_core::verify_parsed(&self.0, &hdr, ctx, message, signature) { Ok(()) } else { Err(VerifyError::InvalidSignature) }
    }

    /// Begin streaming verification over `(ctx, message)` without buffering `message`.
    /// Validates `ctx.len() <= 255` and the full signature header upfront before hashing any bytes.
    pub fn verifier<'a>(&self, ctx: &[u8], signature: &'a [u8]) -> Result<Verifier<'a>, VerifyError> {
        if ctx.len() > MAX_CTX_LEN {
            return Err(VerifyError::ContextTooLong);
        }
        let hdr = verify_core::parse_and_validate_header(signature).ok_or(VerifyError::InvalidHeader)?;
        verify_core::ensure_init();
        let pub_th = Compressor::new(Mode::Keyed(&hdr.p)).on_this_core();
        let k_msg = verify_core::derive_k_msg(&pub_th, &self.0, &hdr.r, hdr.shape);
        let hasher = verify_core::framed_hasher::<0>(&k_msg, ctx, None);
        Ok(Verifier { vk: self.0, hdr, pub_th, hasher, signature })
    }
}

impl AsRef<[u8]> for VerifyingKey {
    #[inline]
    fn as_ref(&self) -> &[u8] {
        &self.0
    }
}

impl TryFrom<&[u8]> for VerifyingKey {
    type Error = InvalidVerifyingKey;

    #[inline]
    fn try_from(bytes: &[u8]) -> Result<Self, Self::Error> {
        let arr: [u8; VERIFYING_KEY_LEN] = bytes.try_into().map_err(|_| InvalidVerifyingKey)?;
        Ok(Self(arr))
    }
}

impl FromStr for VerifyingKey {
    type Err = InvalidVerifyingKey;

    #[inline]
    fn from_str(s: &str) -> Result<Self, Self::Err> {
        Self::from_base32(s)
    }
}

impl fmt::Debug for VerifyingKey {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let b32 = self.to_base32_bytes();
        let s = core::str::from_utf8(&b32).unwrap_or("<b32>");
        write!(f, "VerifyingKey({s})")
    }
}

impl fmt::Display for VerifyingKey {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let b32 = self.to_base32_bytes();
        let s = core::str::from_utf8(&b32).unwrap_or("<b32>");
        f.write_str(s)
    }
}

/// Zero-allocation streaming verifier initialized by [`VerifyingKey::verifier`].
pub struct Verifier<'a> {
    vk: [u8; VERIFYING_KEY_LEN],
    hdr: verify_core::ParsedHeader,
    pub_th: Compressor,
    hasher: Hasher,
    signature: &'a [u8],
}

impl<'a> Verifier<'a> {
    /// Feed the next slice of message bytes into `H_MSG`.
    #[inline]
    pub fn update(&mut self, chunk: &[u8]) {
        self.hasher.update(chunk);
    }

    /// Finalize `H_MSG` and run constant-time `VerifyCore` (`H_VK` check).
    pub fn verify(self) -> Result<(), VerifyError> {
        let d_msg = *self.hasher.finalize().as_bytes();
        let x = verify_core::derive_x(&self.pub_th, &d_msg, &self.hdr.r);
        if verify_core::verify_core_from_x(&self.pub_th, &self.vk, &self.hdr, &x, self.signature) { Ok(()) } else { Err(VerifyError::InvalidSignature) }
    }
}

#[cfg(feature = "std")]
impl std::io::Write for Verifier<'_> {
    #[inline]
    fn write(&mut self, buf: &[u8]) -> std::io::Result<usize> {
        self.update(buf);
        Ok(buf.len())
    }

    #[inline]
    fn flush(&mut self) -> std::io::Result<()> {
        Ok(())
    }
}

/// Internal protocol building blocks shared exclusively with the companion `blincs` signer crate.
#[doc(hidden)]
pub mod __internal {
    pub use crate::coding::{parse_selector, wots_mt_unrank};
    pub use crate::shape::{
        BASE_HEADER_LEN, FORS_A, FORS_K, FORS_SECTION_LEN, FORS_T, InvalidShape, KEY_LEN, N, Shape, T_H_SALT_IN, T_H_SALT_OUT, T_PK_SEED, T_SK_PRF, T_SK_TREE,
        WOTS_LAYER_LEN, WOTS_LEN, WOTS_STEPS, t_fors_leaf, t_fors_node, t_fors_prf, t_ht_node, t_wots_chain, t_wots_fold, t_wots_prf,
    };
    pub use crate::verify_core::{
        compress_at_16, compute_vk, ct_eq, ct_eq_slice, derive_k_msg, derive_x, ensure_init, fold11, framed_hasher, hash_framed_slice,
        parse_and_validate_header, quadfold64, verify_core_from_x,
    };
}
