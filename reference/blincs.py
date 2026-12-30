#!/usr/bin/env python3
"""Clean-room pure-Python verification oracle for BLINCS (Option 3 + SME2-Contiguous Design X).

Verifies all 6 canonical Option 3 + Design X KAT vectors (fixed 68 B header, H = 8..=46,
including H=46 hi6 spill bits) plus negative tamper and reserved-bit controls.
"""

import argparse
import json
import struct
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import blake3 as b3  # noqa: E402

M40 = (1 << 40) - 1


def hi6(x: int) -> int:
    return (x >> 40) << 58


def t_wots_chain(l: int, pos: int, c: int, step: int) -> int:
    return hi6(pos) | (1 << 54) | (0 << 51) | (l << 49) | ((pos & M40) << 8) | (c << 2) | step


def t_wots_prf(l: int, pos: int, pair: int) -> int:
    return hi6(pos) | (1 << 54) | (1 << 51) | (l << 49) | ((pos & M40) << 5) | pair


def t_wots_fold(l: int, pos: int, st: int) -> int:
    return hi6(pos) | (1 << 54) | (2 << 51) | (l << 49) | ((pos & M40) << 9) | st


def t_fors_fold(j: int, st: int) -> int:
    return hi6(j) | (1 << 54) | (3 << 51) | ((j & M40) << 4) | st


def t_ht_node(l: int, tree: int, hl: int, h: int, u: int) -> int:
    q = (tree << hl) | ((1 << (hl - h)) + u)
    return hi6(q) | (1 << 54) | (4 << 51) | (l << 40) | (q & M40)


def t_kdf(dom: int, tag: int) -> int:
    return (1 << 54) | (5 << 51) | (dom << 47) | tag


def t_fors(role: int, j: int, i: int, low12: int) -> int:
    return hi6(j) | (role << 56) | ((j & M40) << 16) | (i << 12) | low12


def thash(kw, data: bytes, t: int, out_len: int) -> bytes:
    assert len(data) <= 64 and out_len in (16, 32)
    flags = b3.KEYED_HASH | b3.CHUNK_START | b3.CHUNK_END | b3.ROOT
    return b3._bytes(b3.compress(kw, b3._words(data), t, len(data), flags))[:out_len]


def h_vk(p: bytes, root: bytes, shape4: bytes) -> bytes:
    return b3.hash(b"BLINCS-VK-v1" + p + root + shape4)[:24]


def ctx_frame(ctx: bytes, msg: bytes) -> bytes:
    if len(ctx) > 255:
        raise ValueError("context too long")
    return bytes([0x00, len(ctx)]) + ctx + msg


def unpack_shape4(s4: bytes):
    v = struct.unpack("<I", s4)[0]
    ver = (v >> 27) & 0x1F
    if ver != 1:
        raise ValueError("invalid shape4 version")
    if (v >> 26) & 1:
        raise ValueError("reserved shape4 bit 26 set")
    d = (v & 3) + 1
    hs = [(v >> (2 + 6 * i)) & 0x3F for i in range(4)]
    if not (1 <= d <= 4):
        raise ValueError("invalid shape4 layers")
    if any(not (1 <= hs[i] <= 40) for i in range(d)) or any(hs[i] != 0 for i in range(d, 4)):
        raise ValueError("invalid shape4 heights")
    H = sum(hs[:d])
    if not (8 <= H <= 46):
        raise ValueError("invalid total height")
    return d, hs[:d], H


def comb(x: int, m: int) -> int:
    if m > x:
        return 0
    m = min(m, x - m)
    res = 1
    for i in range(1, m + 1):
        res = (res * (x - m + i)) // i
    return res


def unrank_comb(n: int, k: int, r: int):
    top = n - 1
    p = [0] * k
    for j in range(k - 1, -1, -1):
        m = j + 1
        x = top
        c = comb(x, m)
        while c > r:
            c = (c * (x - m)) // x
            x -= 1
        p[j] = x
        r -= c
        top = x - 1
    return p


def wots_mt_unrank(d16: bytes):
    lo, hi = struct.unpack("<QQ", d16)
    r0 = lo & ((1 << 57) - 1)
    r1 = ((lo >> 57) | (hi << 7)) & ((1 << 35) - 1)
    r2 = (hi >> 28) & ((1 << 24) - 1)
    r3 = (hi >> 52) & ((1 << 12) - 1)
    avail = list(range(64))
    v = [4] * 64
    for b, (k, r) in enumerate([(23, r0), (14, r1), (12, r2), (9, r3)]):
        ps = unrank_comb(len(avail), k, r)
        for idx in ps:
            v[avail[idx]] = b
        ps_set = set(ps)
        avail = [c for i, c in enumerate(avail) if i not in ps_set]
    return v


def fold11(pw, roots, j: int) -> bytes:
    g0 = thash(pw, b"".join(roots[0:4]), t_fors_fold(j, 0), 16)
    g1 = thash(pw, b"".join(roots[4:8]), t_fors_fold(j, 1), 16)
    g2 = thash(pw, b"".join(roots[8:11]), t_fors_fold(j, 2), 16)
    return thash(pw, g0 + g1 + g2, t_fors_fold(j, 3), 16)


def quadfold64(pw, nodes, l: int, pos: int) -> bytes:
    m16 = [thash(pw, b"".join(nodes[4 * i : 4 * i + 4]), t_wots_fold(l, pos, i), 16) for i in range(16)]
    m4 = [thash(pw, b"".join(m16[4 * i : 4 * i + 4]), t_wots_fold(l, pos, 16 + i), 16) for i in range(4)]
    return thash(pw, b"".join(m4), t_wots_fold(l, pos, 20), 16)


def verify(vk: bytes, ctx: bytes, msg: bytes, sig: bytes) -> bool:
    if len(vk) != 24 or len(ctx) > 255 or len(sig) < 68:
        return False
    s4 = sig[0:4]
    try:
        d, hs, H = unpack_shape4(s4)
    except ValueError:
        return False
    hdr = 68
    if len(sig) != hdr + 2288 + 1024 * d + 16 * H:
        return False
    p = sig[4:36]
    r = sig[36:68]
    pw = b3.key_words(p)

    cf = ctx_frame(ctx, msg)
    k_msg = thash(pw, r + vk + s4, t_kdf(0xC, 0), 32)
    d_msg = b3.keyed_hash(k_msg, cf)
    X = thash(pw, d_msg + r, t_kdf(0x1, 0), 32)
    xs = [struct.unpack("<H", X[2 * i : 2 * i + 2])[0] & 0x0FFF for i in range(11)]
    J = struct.unpack("<Q", X[24:32])[0] & ((1 << H) - 1)

    off = hdr
    y = [thash(pw, sig[off + 16 * i : off + 16 * (i + 1)], t_fors(2, J, i, xs[i]), 16) for i in range(11)]
    off += 176
    idx = list(xs)
    for h in range(1, 13):
        for i in range(11):
            sib = sig[off : off + 16]
            off += 16
            blk = (sib + y[i]) if (idx[i] & 1) else (y[i] + sib)
            idx[i] >>= 1
            y[i] = thash(pw, blk, t_fors(3, J, i, (1 << (12 - h)) + idx[i]), 16)
    cur = fold11(pw, y, J)

    rem = J
    for l in range(d):
        hl = hs[l]
        leaf = rem & ((1 << hl) - 1)
        tree = rem >> hl
        pos = (tree << hl) | leaf
        rem = tree
        v = wots_mt_unrank(cur)
        ends = []
        for c in range(64):
            x = sig[off : off + 16]
            off += 16
            for step in range(4 - v[c], 4):
                x = thash(pw, x, t_wots_chain(l, pos, c, step), 16)
            ends.append(x)
        cur = quadfold64(pw, ends, l, pos)
        u = leaf
        for h in range(1, hl + 1):
            sib = sig[off : off + 16]
            off += 16
            blk = (sib + cur) if (u & 1) else (cur + sib)
            u >>= 1
            cur = thash(pw, blk, t_ht_node(l, tree, hl, h, u), 16)
    return off == len(sig) and h_vk(p, cur, s4) == vk


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--verify-kat", required=True)
    args = ap.parse_args()
    kats = json.loads(Path(args.verify_kat).read_text())
    if len(kats) != 6:
        raise SystemExit(f"Expected 6 canonical Option 3 + Design X KATs, found {len(kats)}")
    for k in kats:
        vk = bytes.fromhex(k["vk"])
        ctx = bytes.fromhex(k["ctx"])
        msg = bytes.fromhex(k["msg"])
        sig = bytes.fromhex(k["sig"])
        if not verify(vk, ctx, msg, sig):
            raise SystemExit(f"KAT {k['name']} failed verify")
        # Negative tamper check
        bad = bytearray(sig)
        bad[-1] ^= 1
        if verify(vk, ctx, msg, bytes(bad)):
            raise SystemExit(f"KAT {k['name']} accepted tampered sig")
        if verify(vk, ctx, msg + b"\x00", sig):
            raise SystemExit(f"KAT {k['name']} accepted tampered msg")
        # Reserved bit 26 (retired has_e_hi) must always fail closed.
        bad_bit26 = bytearray(sig)
        bad_bit26[3] |= 0x04
        if verify(vk, ctx, msg, bytes(bad_bit26)):
            raise SystemExit(f"KAT {k['name']} accepted reserved bit 26")
    print(f"Python Option 3 + Design X oracle: {len(kats)}/{len(kats)} KATs + negative controls PASSED!")


if __name__ == "__main__":
    main()
