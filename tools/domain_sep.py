#!/usr/bin/env python3
"""Static Design X domain separation & strict Volatile boundary checker."""

import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]

# Forbidden persistence-side WAL identifiers (strict Volatile-only boundary).
FORBIDDEN_PERSISTENCE = (
    "PersistentSignet",
    "PersistentSigningKey",
    "slots.yolo.wal",
    "db_degraded",
    "MAX_TRIES",
)


def main():
    # 1. Enforce strict Volatile boundary across all Rust sources.
    for path in list((ROOT / "src").rglob("*.rs")) + list((ROOT / "crates").rglob("*.rs")):
        txt = path.read_text(encoding="utf-8")
        for term in FORBIDDEN_PERSISTENCE:
            if term in txt:
                sys.exit(f"FAIL: forbidden persistence term {term!r} found in {path}")

    # 2. Enforce active (uncommented) `#![forbid(unsafe_code)]` in standalone verifier crate.
    vlib = (ROOT / "crates/blincs-verify/src/lib.rs").read_text(encoding="utf-8")
    if not re.search(r"(?m)^\s*#!\[forbid\(unsafe_code\)\]", vlib):
        sys.exit("FAIL: crates/blincs-verify/src/lib.rs missing active #![forbid(unsafe_code)] attribute")

    # 3. Verify all 10 Design X tweak constructors exist in shape.rs.
    shape_rs = (ROOT / "crates/blincs-verify/src/shape.rs").read_text(encoding="utf-8")
    for fn_name in (
        "t_wots_chain",
        "t_wots_prf",
        "t_wots_fold",
        "t_fors_fold",
        "t_ht_node",
        "t_kdf",
        "t_fors",
        "t_fors_prf",
        "t_fors_leaf",
        "t_fors_node",
    ):
        if f"pub const fn {fn_name}(" not in shape_rs:
            sys.exit(f"FAIL: missing Design X tweak constructor {fn_name} in shape.rs")

    # 4. Verify SecretKey secret fields never leak outside src/params.rs.
    for path in (ROOT / "src").rglob("*.rs"):
        if path.name == "params.rs":
            continue
        txt = path.read_text(encoding="utf-8")
        if re.search(r"\b(sk_tree|sk_prf)\b", txt):
            sys.exit(f"FAIL: secret key field referenced outside params.rs in {path}")

    # 5. Verify local host `Randomness` ratchet context strings are distinct and non-empty.
    rand_rs = (ROOT / "src/randomness.rs").read_text(encoding="utf-8")
    rand_ctxs = re.findall(r'(?m)^const (CTX_[A-Z_]+):\s*&str\s*=\s*"([^"]+)";', rand_rs)
    expected_rand_ctxs = {"CTX_MIX", "CTX_NEXT_SEED", "CTX_RUN_KEY"}
    found_names = {name for name, _ in rand_ctxs}
    if found_names != expected_rand_ctxs:
        sys.exit(f"FAIL: randomness.rs context set {found_names} != expected {expected_rand_ctxs}")
    vals = [v for _, v in rand_ctxs]
    if len(set(vals)) != len(vals) or any(not v.startswith("BLINCS ") for v in vals):
        sys.exit(f"FAIL: randomness.rs context strings must be distinct and BLINCS-prefixed: {vals}")

    print("domain_sep: Option 3 + Design X domains, #![forbid(unsafe_code)], randomness contexts, and strict Volatile boundary PASSED!")


if __name__ == "__main__":
    main()
