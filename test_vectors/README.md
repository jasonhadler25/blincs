> **Specification status:** [`BLINCS_SPEC.pdf` on `blincs-paper` `main`](https://github.com/servil-software-factory/blincs-paper/blob/main/BLINCS_SPEC.pdf) is **deprecated** (older `48 B` VK / `6,656 B` signature revision). The **current BLINCS definition** covered by these vectors (**Option 3 + Design X**) is in [**`servil-software-factory/blincs-paper#162`**](https://github.com/servil-software-factory/blincs-paper/issues/162) (starting at the [Option 3 decision update](https://github.com/servil-software-factory/blincs-paper/issues/162#issuecomment-8016152182) and [Design X lock](https://github.com/servil-software-factory/blincs-paper/issues/162#issuecomment-8018365011)).

# Canonical BLINCS Option 3 + Design X Test Vectors

Canonical byte-for-byte test vectors for **BLINCS** (**Option 3 + Design X**: `32 B` master seed, `24 B` hashed verifying key `H_VK = BLAKE3("BLINCS-VK-v1" || P || root || shape4)[0..24]` with 39-character lowercase RFC 4648 Base32, self-describing `shape4` header across `8 <= H <= 46`, unified binary `FORS` `F2(11 x 2^12)` + 4-call `Fold11`, zero-table `WOTS-MT` `w = 5, L = 64, S = 89` + `QuadFold64`, and `5,972`-byte canonical Volatile `[10, 10, 14]` wire layout).

All 6 vectors in `blincs_opt3_designx_kat.json` are checked across:
1. Host `blincs::SigningKey` (Volatile shapes)
2. `#![no_std]` `blincs::CompactSigningKey` (canonical Volatile `[10, 10, 14]`)
3. `#![no_std]` `blincs_verify::VerifyingKey::verify` (all 6 shapes, `8 <= H <= 46`)
4. `#![no_std]` `blincs_verify::VerifyingKey::verifier` (streaming `Verifier`, all 6 shapes)
5. Independent pure-Python standard-BLAKE3 oracle [`reference/blincs.py`](../reference/blincs.py)

## `blincs_opt3_designx_kat.json`

- **SHA-256:** `2a82b85a0f5002a6d897308a79f1e3a4094b88ffd69e4e372333c8ae6e4ce63f`
- **BLAKE3:**  `a41394c5ae391581e2c3c31063cb898540f923a15f149e495ae0f7377943dd6a`
- **Vectors (6):** `[4, 4]`, `[4, 4, 4]`, `[18, 13]` (`H = 31`), `[18, 8, 14]` (`H = 40`), `[18, 9, 9, 10]` (`H = 46`, `t[63:58]` overflow bits), and canonical Volatile `[10, 10, 14]` (`H = 34`, `5,972 B`), all with fixed `68 B` headers and `60 B` `K_MSG` derivation (`R[0..32] || VK[0..24] || shape4`), plus negative tamper and reserved-bit controls in `reference/blincs.py` and `tests/kats_and_quorum.rs`.
