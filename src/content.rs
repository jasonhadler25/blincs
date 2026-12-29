//! Option 3 message framing (`ctxFrame`), 3-call `Hedged-1-NMAC` (`HPRF`), and 3-call `H_MSG`
//! for both contiguous slices and two-pass streaming producers.

use crate::SignError;
use crate::params::{
    MAX_CTX_LEN, SALT_LEN, SecretKey, Shape, T_H_SALT_IN, T_H_SALT_OUT, VERIFYING_KEY_LEN, ct_eq, derive_k_msg, derive_x, framed_hasher, hash_framed_slice,
};
use blake3_servil_core::throughput::Compressor;

/// Prepared per-signature message outputs (`R`, `D_msg`, `X`) for canonical Volatile `[10, 10, 14]`.
pub(crate) struct PreparedMessage {
    pub(crate) r: [u8; SALT_LEN],
    #[cfg(feature = "std")]
    pub(crate) d_msg: [u8; 32],
    pub(crate) x: [u8; 32],
}

#[inline]
fn finalize_salt(prf_oc: &Compressor, d_salt: &[u8; 32], opt_rand: &[u8; SALT_LEN]) -> [u8; SALT_LEN] {
    let mut blk64 = [0u8; 64];
    blk64[0..32].copy_from_slice(d_salt);
    blk64[32..64].copy_from_slice(opt_rand);
    *prf_oc.compress_at(&blk64, T_H_SALT_OUT).as_bytes()
}

/// Compute `(R, D_msg, X)` in one slice pass (`has_e_hi = false`, `e_hi = 0`).
pub(crate) fn prepare_sign_slice(sk: &SecretKey, vk: &[u8; VERIFYING_KEY_LEN], opt_rand: &[u8; SALT_LEN], ctx: &[u8], message: &[u8]) -> PreparedMessage {
    assert!(ctx.len() <= MAX_CTX_LEN, "BLINCS context exceeds 255 bytes");
    let prf_oc = sk.prf_on_core();
    let k_in = *prf_oc.compress_at(opt_rand, T_H_SALT_IN).as_bytes();
    let d_salt = hash_framed_slice::<8>(&k_in, ctx, message);
    let r = finalize_salt(&prf_oc, &d_salt, opt_rand);

    let pub_oc = sk.pub_on_core();
    let k_msg = derive_k_msg(&pub_oc, vk, &r, Shape::VOLATILE_10_10_14, 0);
    let d_msg = hash_framed_slice::<0>(&k_msg, ctx, message);
    let x = derive_x(&pub_oc, &d_msg, &r);
    PreparedMessage {
        r,
        #[cfg(feature = "std")]
        d_msg,
        x,
    }
}

/// Compute `(R, D_msg, X)` over a streaming 2-pass producer, verifying identical byte count and
/// identical `D_salt` across pass 1 and pass 2 (fail-closed `SignError::StreamChanged`).
pub(crate) fn prepare_sign_stream<E>(
    sk: &SecretKey,
    vk: &[u8; VERIFYING_KEY_LEN],
    opt_rand: &[u8; SALT_LEN],
    ctx: &[u8],
    mut feed: impl FnMut(&mut dyn FnMut(&[u8])) -> Result<(), E>,
) -> Result<PreparedMessage, SignError<E>> {
    assert!(ctx.len() <= MAX_CTX_LEN, "BLINCS context exceeds 255 bytes");
    let prf_oc = sk.prf_on_core();
    let k_in = *prf_oc.compress_at(opt_rand, T_H_SALT_IN).as_bytes();
    let mut h_salt1 = framed_hasher::<8>(&k_in, ctx, None);
    let mut len1 = 0u64;
    feed(&mut |chunk| {
        len1 = len1.checked_add(chunk.len() as u64).expect("message length overflow");
        h_salt1.update(chunk);
    })
    .map_err(SignError::Producer)?;
    let d_salt1 = *h_salt1.finalize().as_bytes();
    let r = finalize_salt(&prf_oc, &d_salt1, opt_rand);

    let pub_oc = sk.pub_on_core();
    let k_msg = derive_k_msg(&pub_oc, vk, &r, Shape::VOLATILE_10_10_14, 0);
    let mut h_salt2 = framed_hasher::<8>(&k_in, ctx, Some(len1));
    let mut h_msg = framed_hasher::<0>(&k_msg, ctx, Some(len1));
    let mut len2 = 0u64;
    feed(&mut |chunk| {
        len2 = len2.checked_add(chunk.len() as u64).expect("message length overflow");
        h_salt2.update(chunk);
        h_msg.update(chunk);
    })
    .map_err(SignError::Producer)?;
    let d_salt2 = *h_salt2.finalize().as_bytes();
    if len1 != len2 || !ct_eq(&d_salt1, &d_salt2) {
        return Err(SignError::StreamChanged);
    }
    let d_msg = *h_msg.finalize().as_bytes();
    let x = derive_x(&pub_oc, &d_msg, &r);
    Ok(PreparedMessage {
        r,
        #[cfg(feature = "std")]
        d_msg,
        x,
    })
}
