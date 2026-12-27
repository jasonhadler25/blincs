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

- **SHA-256:** `e63e05ef1d03bc8feaf806f274f61339d0d294f7ad42f15fba8f23c01cbd3f03`
- **BLAKE3:**  `02dbcf456aca0dd5a9f349024827dae2b47831387d4009e1fabb91a57475971a`
- **Vectors (6):** `[4, 4]`, `[4, 4, 4]`, `[18, 14]`, `[18, 8, 14]` (`H = 40`), `[18, 14, 14]` (`H = 46`, `t[63:58]` overflow bits), and canonical Volatile `[10, 10, 14]` (`H = 34`, `5,972 B`), plus negative tamper controls in `reference/blincs.py` and `tests/kats_and_quorum.rs`.
