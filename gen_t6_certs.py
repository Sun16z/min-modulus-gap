#!/usr/bin/env python3
"""
Generate pure-kernel Lean 4 refutation certificates for the two non-cyclic finite abelian
groups of order in [42, 47] at n = 6:
  1. G44 = ZMod 2 × ZMod 2 × ZMod 11 (no order-2 differences) -> ~8.2k nodes
  2. G45 = ZMod 3 × ZMod 3 × ZMod 5  (odd order)              -> ~23.1k nodes
Zero `native_decide`: verified strictly by the Lean 4 kernel via `decide +kernel`.
"""
from collections import Counter

ALPH = "0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz+/"
assert len(ALPH) == 64

def encode_num(v: int) -> str:
    assert 0 <= v < 64 * 64, f"wid out of range: {v}"
    return ALPH[v // 64] + ALPH[v % 64]

def add44(x: int, y: int) -> int:
    a1, b1, c1 = x // 22, (x // 11) % 2, x % 11
    a2, b2, c2 = y // 22, (y // 11) % 2, y % 11
    return ((a1 + a2) % 2) * 22 + ((b1 + b2) % 2) * 11 + ((c1 + c2) % 11)

def smul44(k: int, x: int) -> int:
    a, b, c = x // 22, (x // 11) % 2, x % 11
    return ((k * a) % 2) * 22 + ((k * b) % 2) * 11 + ((k * c) % 11)

def add45(x: int, y: int) -> int:
    a1, b1, c1 = x // 15, (x // 5) % 3, x % 5
    a2, b2, c2 = y // 15, (y // 5) % 3, y % 5
    return ((a1 + a2) % 3) * 15 + ((b1 + b2) % 3) * 5 + ((c1 + c2) % 5)

def smul45(k: int, x: int) -> int:
    a, b, c = x // 15, (x // 5) % 3, x % 5
    return ((k * a) % 3) * 15 + ((k * b) % 3) * 5 + ((k * c) % 5)

def get_witness(add_fn, smul_fn, b_list: list[int]):
    """Find ks (len = len(b_list), sum <= len+1, ks[0] != 1, sum ks_i * b_i = sum b_i)."""
    m = len(b_list)
    B = m + 1
    target = 0
    for b in b_list:
        target = add_fn(target, b)
    def rec(idx: int, rem: int, acc: int):
        if idx == m:
            return [] if acc == target else None
        b = b_list[idx]
        order = ([0, 2] + list(range(3, rem + 1))) if idx == 0 else ([1, 0, 2] + list(range(3, rem + 1)))
        for k in order:
            if k <= rem:
                res = rec(idx + 1, rem - k, add_fn(acc, smul_fn(k, b)))
                if res is not None:
                    return [k] + res
        return None
    return rec(0, B, 0)

def gen_raw_44(v1: int):
    """Stream for G44 starting at l = [v1 * 11 + 1] (c1 = 1), choosing 4 strictly increasing c in 2..10."""
    stream = []
    def dfs(depth: int, l: list[int], c_lo: int):
        if depth == 0:
            for c in range(c_lo, 11):
                for v in range(4):
                    x = v * 11 + c
                    w = get_witness(add44, smul44, [x] + l)
                    assert w is not None, f"Valid 6-set in G44: {[x] + l}"
                    stream.append(tuple(w))
        else:
            for c in range(c_lo, 11 - depth):
                for v in range(4):
                    x = v * 11 + c
                    l_next = [x] + l
                    w = get_witness(add44, smul44, l_next)
                    if w is not None:
                        stream.append(tuple(w))
                    else:
                        stream.append(None)
                        dfs(depth - 1, l_next, c + 1)
    stream.append(None)
    dfs(3, [v1 * 11 + 1], 2)
    return stream

def gen_raw_45():
    """Stream for G45 starting at l = [15] = (1, 0, 0), choosing 4 elements from [1..44] \\ {15}."""
    stream = []
    elems = [x for x in range(1, 45) if x != 15]
    def dfs(depth: int, l: list[int], xs: list[int]):
        if depth == 0:
            for x in xs:
                w = get_witness(add45, smul45, [x] + l)
                assert w is not None, f"Valid 6-set in G45: {[x] + l}"
                stream.append(tuple(w))
        else:
            for idx, x in enumerate(xs):
                if len(xs) - 1 - idx < depth:
                    break
                l_next = [x] + l
                w = get_witness(add45, smul45, l_next)
                if w is not None:
                    stream.append(tuple(w))
                else:
                    stream.append(None)
                    dfs(depth - 1, l_next, xs[idx + 1:])
    stream.append(None)
    dfs(3, [15], elems)
    return stream

def main():
    s44_0 = gen_raw_44(0)
    s44_1 = gen_raw_44(1)
    s45 = gen_raw_45()

    freq = Counter()
    for s in (s44_0, s44_1, s45):
        for item in s:
            if item is not None:
                freq[item] += 1

    ordered = [w for w, _ in freq.most_common()]
    w_to_id = {w: idx + 1 for idx, w in enumerate(ordered)}
    wt_entries = ["[]"] + ["[" + ", ".join(map(str, w)) + "]" for w in ordered]

    enc44_0 = "".join(encode_num(0 if x is None else w_to_id[x]) for x in s44_0)
    enc44_1 = "".join(encode_num(0 if x is None else w_to_id[x]) for x in s44_1)
    enc45 = "".join(encode_num(0 if x is None else w_to_id[x]) for x in s45)

    lines = [
        "import MinModulusGapT6Core",
        "",
        "namespace MinModulusGap.T6Cert",
        "",
        "open MinModulusGap.T6Core",
        "",
        f"private def wt : List (List ℕ) := [{', '.join(wt_entries)}]",
        "",
        f'private def cert44_0 : String := "{enc44_0}"',
        f'private def cert44_1 : String := "{enc44_1}"',
        f'private def cert45 : String := "{enc45}"',
        "",
        "set_option maxRecDepth 2000000 in",
        "theorem hc44_0 : checkCert44 wt 1 cert44_0 = true := by decide +kernel",
        "",
        "set_option maxRecDepth 2000000 in",
        "theorem hc44_1 : checkCert44 wt 12 cert44_1 = true := by decide +kernel",
        "",
        "set_option maxRecDepth 2000000 in",
        "theorem hc45 : checkCert45 wt cert45 = true := by decide +kernel",
        "",
        "theorem not_valid_G44 (g : Fin 6 → G44) (hg : ValidTuple g)",
        "    (hno2 : ∀ i j : Fin 6, i ≠ j → 2 • (g i - g j) ≠ 0) : False :=",
        "  not_validTuple_G44_of_cert wt cert44_0 cert44_1 hc44_0 hc44_1 g hg hno2",
        "",
        "theorem not_valid_G45 (g : Fin 6 → G45) (hg : ValidTuple g) : False :=",
        "  not_validTuple_G45_of_cert wt cert45 hc45 g hg",
        "",
        "end MinModulusGap.T6Cert",
        "",
    ]

    with open("MinModulusGapT6Cert.lean", "w") as f:
        f.write("\n".join(lines))

    print(f"Wrote MinModulusGapT6Cert.lean:")
    print(f"  G44 (v1=0): {len(s44_0)} nodes, G44 (v1=1): {len(s44_1)} nodes")
    print(f"  G45:        {len(s45)} nodes")
    print(f"  Total:      {len(s44_0) + len(s44_1) + len(s45)} nodes, {len(ordered)} distinct witnesses")

if __name__ == "__main__":
    main()
