//! BLINCS — strictly Volatile stateless post-quantum digital signatures in Rust
//! (Option 3 + Design X, `SLINCS[BLAKE3]`) with generic weighted-threshold quorum and batch
//! verification ([`quorum`]).
//!
//! **Scope:** Strictly Volatile-side signer (`has_e_hi = false`, zero on-disk signing-state WAL),
//! paired with the unified standalone `#![no_std]` `#![forbid(unsafe_code)]` verifier
//! [`blincs_verify`] that verifies all valid Option 3 + Design X wire signatures across
//! `8 <= H <= 46`.
//!
//! - **Verifying key ([`VerifyingKey`]):** 24 bytes
//!   (`BLAKE3("BLINCS-VK-v1" || P || root || shape4)[0..24]`), canonical 39-character lowercase
//!   RFC 4648 Base32.
//! - **Canonical Volatile profile (`[10, 10, 14]`):** `5,972`-byte signature, `515` short-message
//!   Verify compressions, `10^9`-signature per-key budget.
//! - **Weighted quorum & batch verification ([`quorum`]):** Exact `u128` threshold verification
//!   (`StrictTwoThirds`, `AtLeastTwoThirds`, `StrictMajority`, `AtLeast(NonZeroU128)`) with upfront
//!   `O(1)` pre-screening, descending-weight scheduling, and dual-direction short-circuiting.
//!
//! # Contract
//!
//! - **Fail-closed verification:** [`VerifyingKey::verify`] and [`blincs_verify`] allocate zero
//!   heap memory and return `Err(VerifyError)` on every malformed or invalid input (`ctx.len() <= 255`).
//! - **Crash-only signing self-check:** Every signing entry point runs mandatory pre-release
//!   `VerifyCore` before returning a signature, terminating immediately with zero fail-stop I/O on
//!   any internal mismatch (`std::process::abort()` under `std`, trapping panic under `#![no_std]`).
//!   Streaming `sign_with` returns `Err(SignError::StreamChanged)` if the stream changes between
//!   passes; cumulative inputs above `u64::MAX` bytes panic immediately.
//! - **Caller obligations & full contract:** Call [`initialize`] once at process startup before
//!   signing, key generation, or `Randomness` operations. Authenticate [`VerifyingKey`] out-of-band,
//!   stay within `10^9` total signatures per key, keep `blincs.salt` private (or pass fresh 32-byte
//!   TRNG bytes to [`CompactSigningKey`]), and build production signers with `panic = "abort"`. Full
//!   operator obligations live in `SECURITY.md` in the repository root.
//! - **Internal details:** Private helper modules, rebuildable cache representations, and human
//!   error prose are internal implementation details and not part of the compatibility contract.
//!
//! ```rust
//! use blincs::{CompactSigningKey, VOLATILE_SIG_LEN};
//!
//! blincs::initialize();
//! // Zero-allocation `#![no_std]` CompactSigningKey (canonical Volatile `[10, 10, 14]`):
//! let compact = CompactSigningKey::from_seed(&[0x77u8; 32]);
//! let mut out = [0u8; VOLATILE_SIG_LEN];
//! compact.sign_into(&[0x22u8; 32], b"demo", b"compact", &mut out);
//! assert!(compact.verifying_key().verify(b"demo", b"compact", &out).is_ok());
//! ```
//!
//! **RustCrypto `signature` traits:** Enabled unconditionally under the default `std` feature:
//! `VerifyingKey` implements `signature::Verifier<Signature>` and `Signature` implements
//! `signature::SignatureEncoding`. The trait path verifies with the empty context (`ctx = b""`).
//! `blincs::StreamVerifier` is the streaming verifier struct; `signature::Verifier` is the trait.
//! Method-call syntax on a `VerifyingKey` value selects the inherent 3-argument `verify`. Generic
//! code bound on `V: signature::Verifier<S>` calls the trait method, and concrete code selects it
//! with `signature::Verifier::verify(&vk, message, &sig)`.
//!
//! ```rust
//! # #[cfg(feature = "std")]
//! # {
//! use signature::{SignatureEncoding, Verifier};
//!
//! fn check_and_decode<V, S>(vk: &V, message: &[u8], sig: &S) -> Result<S, signature::Error>
//! where
//!     V: Verifier<S>,
//!     S: SignatureEncoding,
//! {
//!     vk.verify(message, sig)?;
//!     S::try_from(sig.to_bytes().as_ref()).map_err(|_| signature::Error::new())
//! }
//! # fn with_blincs_types(vk: &blincs::VerifyingKey, sig: &blincs::Signature) -> Result<blincs::Signature, signature::Error> {
//! #     check_and_decode(vk, b"hello, world", sig)
//! # }
//! # }
//! ```

#![cfg_attr(not(feature = "std"), no_std)]

mod compact;
mod content;
mod few_time;
mod one_time;
mod params;
#[cfg(feature = "std")]
mod randomness;

pub use blincs_verify::{
    InvalidVerifyingKey, MAX_CTX_LEN, SALT_LEN, VERIFYING_KEY_BASE32_LEN, VERIFYING_KEY_LEN, VOLATILE_SIG_LEN, Verifier as StreamVerifier, VerifyError,
    VerifyingKey, quorum,
};
pub use compact::{CompactSigningKey, InvalidCompactCache};
#[cfg(feature = "std")]
pub use one_time::SigningWorkspace;
pub use params::{COMPACT_CACHE_LEN, SEED_LEN};
#[cfg(feature = "std")]
pub use randomness::Randomness;

/// Run the `blake3-servil-core` startup self-test and CPU SIMD feature detection
/// (`AVX-512` / `AVX2` / `NEON` / `SME2` / `RVV`).
///
/// Call once at process startup before any signing, key generation, or `Randomness` operation
/// (omitting it panics fail-closed on the first BLAKE3 call). Safe to call multiple times or
/// concurrently.
#[inline]
pub fn initialize() {
    blake3_servil_core::initialize();
}

use core::error::Error;
use core::fmt;
#[cfg(feature = "glitch-hardening")]
use params::ct_eq_slice;
use params::{
    BASE_HEADER_LEN, FORS_K, SecretKey, Shape, VERIFYING_KEY_LEN as VK_LEN, fail_stop, parse_and_validate_header, parse_selector, verify_core_from_x,
};

/// Error returned by streaming signing (`SigningKey::sign_with` / `CompactSigningKey::sign_with_into`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SignError<E> {
    /// The caller's message producer emitted different bytes on pass 2 than on pass 1.
    StreamChanged,
    /// The caller's message producer returned an error.
    Producer(E),
}

impl<E: fmt::Display> fmt::Display for SignError<E> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::StreamChanged => f.write_str("stream changed between signing passes"),
            Self::Producer(e) => write!(f, "message producer failed: {e}"),
        }
    }
}

impl<E: Error + 'static> Error for SignError<E> {
    fn source(&self) -> Option<&(dyn Error + 'static)> {
        match self {
            Self::Producer(e) => Some(e),
            Self::StreamChanged => None,
        }
    }
}

/// Single-owner signing orchestration and pre-release verification gate shared by host
/// `SigningKey` and `#![no_std]` `CompactSigningKey`.
///
/// Writes the 68-byte canonical Volatile `[10, 10, 14]` header (`shape4 || P || R`), parses
/// `(fors_idx, j)`, runs `sign_body` into the signature body (running a second independent
/// execution and comparing in constant time when `glitch-hardening` is enabled), and runs
/// mandatory pre-release `VerifyCore` from `x`, aborting immediately on any detected fault.
pub(crate) fn assemble_and_verify_sig(
    sk: &SecretKey,
    vk: &[u8; VK_LEN],
    r: &[u8; SALT_LEN],
    x: &[u8; 32],
    out: &mut [u8; VOLATILE_SIG_LEN],
    mut sign_body: impl FnMut(&[u16; FORS_K], u64, &mut [u8]),
) {
    let shape = Shape::VOLATILE_10_10_14;
    let mut write_once = |buf: &mut [u8; VOLATILE_SIG_LEN]| {
        let (fors_idx, j) = parse_selector(x, shape, 0);
        buf[0..4].copy_from_slice(&shape.to_bytes());
        buf[4..36].copy_from_slice(sk.public_seed());
        buf[36..68].copy_from_slice(r);
        sign_body(&fors_idx, j, &mut buf[BASE_HEADER_LEN..]);
    };
    write_once(out);
    #[cfg(feature = "glitch-hardening")]
    {
        let mut second = [0u8; VOLATILE_SIG_LEN];
        write_once(&mut second);
        if !ct_eq_slice(out, &second) {
            fail_stop();
        }
    }
    let ok = parse_and_validate_header(out).is_some_and(|hdr| verify_core_from_x(&sk.pub_on_core(), vk, &hdr, x, out));
    if !ok {
        fail_stop();
    }
}

#[cfg(feature = "std")]
mod host {
    use super::{Randomness, SEED_LEN, SignError, VK_LEN, VOLATILE_SIG_LEN, VerifyError, VerifyingKey, assemble_and_verify_sig, parse_and_validate_header};
    use crate::content::{prepare_sign_slice, prepare_sign_stream};
    use crate::few_time::fors_sign_host;
    use crate::one_time::{SigningWorkspace, TopCache, build_top_cache, sign_hypertree_host};
    use crate::params::{FORS_SECTION_LEN, SALT_LEN, SecretKey, Shape, compute_vk};
    use core::fmt;

    /// A heap-owned canonical Volatile `[10, 10, 14]` BLINCS wire signature (`5,972` B).
    #[derive(Clone, PartialEq, Eq)]
    pub struct Signature(Box<[u8; VOLATILE_SIG_LEN]>);

    impl Signature {
        /// Construct a `Signature` from raw canonical `[10, 10, 14]` wire bytes (validating its
        /// Option 3 header and exact length).
        pub fn from_bytes(bytes: &[u8]) -> Result<Self, VerifyError> {
            let hdr = parse_and_validate_header(bytes).ok_or(VerifyError::InvalidHeader)?;
            if hdr.shape != Shape::VOLATILE_10_10_14 {
                return Err(VerifyError::InvalidHeader);
            }
            let arr: Box<[u8; VOLATILE_SIG_LEN]> = bytes.to_vec().into_boxed_slice().try_into().map_err(|_| VerifyError::InvalidHeader)?;
            Ok(Self(arr))
        }

        /// Borrow the raw `5,972`-byte wire signature.
        #[inline]
        pub fn as_bytes(&self) -> &[u8; VOLATILE_SIG_LEN] {
            &self.0
        }
    }

    impl AsRef<[u8]> for Signature {
        #[inline]
        fn as_ref(&self) -> &[u8] {
            &self.0[..]
        }
    }

    impl TryFrom<&[u8]> for Signature {
        type Error = VerifyError;

        #[inline]
        fn try_from(bytes: &[u8]) -> Result<Self, Self::Error> {
            Self::from_bytes(bytes)
        }
    }

    /// Return the wire signature as heap bytes (zero copy).
    impl From<Signature> for Box<[u8]> {
        #[inline]
        fn from(sig: Signature) -> Self {
            sig.0
        }
    }

    /// RustCrypto `signature::SignatureEncoding` for the canonical Volatile `[10, 10, 14]` wire
    /// signature (`5,972` B). `to_bytes` returns a heap copy.
    impl signature::SignatureEncoding for Signature {
        type Repr = Box<[u8]>;

        #[inline]
        fn encoded_len(&self) -> usize {
            self.as_bytes().len()
        }
    }

    /// RustCrypto `signature::Verifier` over an in-memory message with the **empty context**: it
    /// returns `Ok(())` exactly when `VerifyingKey::verify(b"", msg, sig.as_bytes())` returns
    /// `Ok(())`. A signature made with a different context fails here. This path accepts the
    /// canonical Volatile `[10, 10, 14]` [`Signature`] only; the inherent [`VerifyingKey::verify`]
    /// accepts each valid shape and each context of 0 to 255 bytes. For a `Signature` value, the
    /// one inherent error is `VerifyError::InvalidSignature`.
    impl signature::Verifier<Signature> for VerifyingKey {
        fn verify(&self, msg: &[u8], sig: &Signature) -> Result<(), signature::Error> {
            VerifyingKey::verify(self, b"", msg, sig.as_bytes()).map_err(|_| signature::Error::new())
        }
    }

    impl fmt::Debug for Signature {
        fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
            write!(f, "Signature({VOLATILE_SIG_LEN} B)")
        }
    }

    /// Host wide-SIMD canonical Volatile `[10, 10, 14]` BLINCS signing key
    /// (`32 B` `master_seed` + `512 KiB` volatile-RAM `TopCache`, `5,972` B signature).
    #[derive(Clone)]
    pub struct SigningKey {
        sk: SecretKey,
        vk: [u8; VK_LEN],
        top_cache: TopCache,
    }

    impl fmt::Debug for SigningKey {
        fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
            f.debug_struct("SigningKey").field("verifying_key", &self.verifying_key()).finish_non_exhaustive()
        }
    }

    impl SigningKey {
        /// Generate a fresh canonical Volatile `[10, 10, 14]` signing key from `randomness`.
        ///
        /// Requires [`crate::initialize`] to have been called once in this process.
        pub fn generate(randomness: &Randomness) -> Self {
            let seed = randomness.draw();
            Self::from_seed(&seed)
        }

        /// Deterministically derive a canonical Volatile `[10, 10, 14]` keypair from `master_seed`.
        ///
        /// Requires [`crate::initialize`] to have been called once in this process.
        pub fn from_seed(master_seed: &[u8; SEED_LEN]) -> Self {
            let sk = SecretKey::derive(*master_seed);
            let top_cache = build_top_cache(&sk);
            let root = top_cache.root();
            let vk = compute_vk(sk.public_seed(), &root, Shape::VOLATILE_10_10_14.to_bytes());
            Self { sk, vk, top_cache }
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

        /// Sign `(ctx, message)` using caller-owned `workspace` and fresh hedged randomness from
        /// `randomness` (fail-closed on RNG error).
        ///
        /// Panics if `ctx.len() > MAX_CTX_LEN` (`255`).
        pub fn sign(&self, workspace: &mut SigningWorkspace, randomness: &Randomness, ctx: &[u8], message: &[u8]) -> Signature {
            let opt_rand = randomness.draw();
            let prep = prepare_sign_slice(&self.sk, &self.vk, &opt_rand, ctx, message);
            randomness.mix_entropy(&prep.d_msg);
            self.assemble_and_verify(workspace, &prep.r, &prep.x)
        }

        /// Two-pass streaming sign over `(ctx, feed)` using caller-owned `workspace` and fresh
        /// hedged randomness from `randomness`.
        ///
        /// Panics if `ctx.len() > MAX_CTX_LEN` (`255`).
        pub fn sign_with<E>(
            &self,
            workspace: &mut SigningWorkspace,
            randomness: &Randomness,
            ctx: &[u8],
            feed: impl FnMut(&mut dyn FnMut(&[u8])) -> Result<(), E>,
        ) -> Result<Signature, SignError<E>> {
            let opt_rand = randomness.draw();
            let prep = prepare_sign_stream(&self.sk, &self.vk, &opt_rand, ctx, feed)?;
            randomness.mix_entropy(&prep.d_msg);
            Ok(self.assemble_and_verify(workspace, &prep.r, &prep.x))
        }

        /// Crate-local deterministic KAT signing helper with explicit `opt_rand` (never exposed publicly).
        #[cfg(test)]
        pub(crate) fn sign_deterministic_kat(&self, workspace: &mut SigningWorkspace, opt_rand: &[u8; SALT_LEN], ctx: &[u8], message: &[u8]) -> Signature {
            let prep = prepare_sign_slice(&self.sk, &self.vk, opt_rand, ctx, message);
            self.assemble_and_verify(workspace, &prep.r, &prep.x)
        }

        fn assemble_and_verify(&self, sc: &mut SigningWorkspace, r: &[u8; SALT_LEN], x: &[u8; 32]) -> Signature {
            let mut out: Box<[u8; VOLATILE_SIG_LEN]> = vec![0u8; VOLATILE_SIG_LEN].into_boxed_slice().try_into().expect("fixed length");
            assemble_and_verify_sig(&self.sk, &self.vk, r, x, &mut out, |fors_idx, j, body| {
                let (fors_out, ht_out) = body.split_at_mut(FORS_SECTION_LEN);
                let fors_root = fors_sign_host(sc, &self.sk, j, fors_idx, fors_out);
                sign_hypertree_host(sc, &self.sk, &self.top_cache, j, fors_root, ht_out);
            });
            Signature(out)
        }
    }
}

#[cfg(feature = "std")]
pub use host::{Signature, SigningKey};

#[cfg(all(test, feature = "std"))]
mod kat_tests {
    use super::{Signature, SigningKey, SigningWorkspace, VOLATILE_SIG_LEN, VerifyingKey, initialize};

    fn from_hex(s: &str) -> Vec<u8> {
        assert_eq!(s.len() % 2, 0);
        (0..s.len()).step_by(2).map(|i| u8::from_str_radix(&s[i..i + 2], 16).unwrap()).collect()
    }

    #[test]
    fn host_signing_key_reproduces_canonical_volatile_kat_byte_for_byte() {
        let raw = include_str!("../test_vectors/blincs_opt3_designx_kat.json");
        let line = raw.lines().map(str::trim).find(|l| l.contains("\"volatile_10_10_14_canon\"")).unwrap();
        let field = |k: &str| -> String {
            let pat = format!("\"{k}\":\"");
            let start = line.find(&pat).unwrap() + pat.len();
            let end = line[start..].find('"').unwrap() + start;
            line[start..end].to_string()
        };
        let seed: [u8; 32] = from_hex(&field("seed")).try_into().unwrap();
        let opt_rand: [u8; 32] = from_hex(&field("opt_rand")).try_into().unwrap();
        let ctx = from_hex(&field("ctx"));
        let msg = from_hex(&field("msg"));
        let vk_bytes: [u8; 24] = from_hex(&field("vk")).try_into().unwrap();
        let vk_b32 = field("vk_b32");
        let want_sig = from_hex(&field("sig"));

        initialize();
        let sk = SigningKey::from_seed(&seed);
        let mut ws = SigningWorkspace::new();
        let vk = VerifyingKey::from_bytes(vk_bytes);
        assert_eq!(sk.verifying_key(), vk);
        assert_eq!(sk.verifying_key().to_string(), vk_b32);

        let sig = sk.sign_deterministic_kat(&mut ws, &opt_rand, &ctx, &msg);
        assert_eq!(sig.as_bytes().len(), VOLATILE_SIG_LEN);
        assert_eq!(sig.as_ref(), sig.as_bytes().as_slice());
        assert_eq!(Signature::try_from(sig.as_bytes().as_slice()).unwrap(), sig);
        vk.verify(&ctx, &msg, sig.as_bytes()).unwrap();
        assert_eq!(sig.as_bytes().as_slice(), want_sig.as_slice(), "host SigningKey canonical KAT mismatch");
    }
}
