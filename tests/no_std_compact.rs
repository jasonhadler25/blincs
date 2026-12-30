//! `#![no_std]` zero-alloc compatibility smoke test for `CompactSigningKey` and `VerifyingKey`.

use blincs::{CompactSigningKey, InvalidCompactCache, VOLATILE_SIG_LEN, VerifyingKey};

#[test]
fn no_std_compact_signing_key_roundtrip() {
    blincs::initialize();
    let seed = [0x42u8; 32];
    let opt_rand = [0x77u8; 32];
    let ctx = b"vnext-canon";
    let msg = b"BLINCS vNext Option 3 Volatile [10,10,14] canonical KAT";
    let sk = CompactSigningKey::from_seed(&seed);
    let vk: VerifyingKey = sk.verifying_key();
    assert_eq!(vk.to_string(), "uohv3ofcqfx4iv6yytddnopk3xnsgi5b7v6ppra");
    assert_eq!("uohv3ofcqfx4iv6yytddnopk3xnsgi5b7v6ppra".parse::<VerifyingKey>().unwrap(), vk);

    let cache = sk.cache_bytes();
    assert_eq!(cache.len(), blincs::COMPACT_CACHE_LEN);
    assert_eq!(cache.len(), 2048);
    let restored = CompactSigningKey::from_seed_and_cache(&seed, vk, &cache).unwrap();
    let mut bad_first = cache;
    bad_first[0] ^= 0x80;
    assert_eq!(CompactSigningKey::from_seed_and_cache(&seed, vk, &bad_first).err(), Some(InvalidCompactCache));
    let mut bad_last = cache;
    bad_last[127 * 16] ^= 0x01;
    assert_eq!(CompactSigningKey::from_seed_and_cache(&seed, vk, &bad_last).err(), Some(InvalidCompactCache));
    let mut wrong_vk_bytes = *vk.as_bytes();
    wrong_vk_bytes[0] ^= 0x01;
    assert_eq!(CompactSigningKey::from_seed_and_cache(&seed, VerifyingKey::from_bytes(wrong_vk_bytes), &cache).err(), Some(InvalidCompactCache));

    let mut sig = [0u8; VOLATILE_SIG_LEN];
    restored.sign_into(&opt_rand, ctx, msg, &mut sig);
    vk.verify(ctx, msg, &sig).unwrap();
}
