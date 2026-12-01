#!/usr/bin/env python3
"""
Generate pure-kernel Lean 4 refutation certificates for Conjecture 1 at n = 6 (N = 42..59).
Zero `native_decide`: every certificate is checked by the Lean 4 kernel via `decide +kernel`.
"""
import math
from collections import Counter

ALPH = "0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz+/"
assert len(ALPH) == 64

def encode_num(v: int) -> str:
    assert 0 <= v < 64 * 64, f"wid out of range: {v}"
    return ALPH[v // 64] + ALPH[v % 64]

def get_witness(N: int, b_list: list[int]):
    """Find a witness ks (len = len(b_list), sum <= len+1, ks[0] != 1, dot ks b_list == sum b_list mod N)."""
    m = len(b_list)
    B = m + 1
    target = sum(b_list) % N
    def rec(idx: int, rem: int, acc: int):
        if idx == m:
            return [] if acc % N == target else None
        b = b_list[idx]
        order = ([0, 2] + list(range(3, rem + 1))) if idx == 0 else ([1, 0, 2] + list(range(3, rem + 1)))
        for k in order:
            if k <= rem:
                res = rec(idx + 1, rem - k, acc + k * b)
                if res is not None:
                    return [k] + res
        return None
    return rec(0, B, 0)

def gen_raw_d1(N: int):
    """Return raw stream of None (branch) or tuple(ks) (leaf) for d = 1 with reflection."""
    stream = []
    def dfs(depth: int, l: list[int], lo: int, hi: int):
        if depth == 0:
            if hi < lo:
                return
            for x in range(lo, hi + 1):
                w = get_witness(N, [x] + l)
                assert w is not None, f"Valid 6-set found at N={N}, l={[x]+l}"
                stream.append(tuple(w))
        else:
            if hi < lo:
                return
            for x in range(lo, hi + 1):
                l_next = [x] + l
                w = get_witness(N, l_next)
                if w is not None:
                    stream.append(tuple(w))
                else:
                    stream.append(None)  # branch
                    next_hi = (N + 1 - x) if (depth - 1 == 2) else hi
                    dfs(depth - 1, l_next, x + 1, next_hi)
    stream.append(None)  # root branch
    dfs(3, [1], 2, (N + 1) // 2)
    return stream

def gen_raw_divs(N: int):
    """Return raw stream for all divisors 1 < d < N of N."""
    stream = []
    divs = [d for d in range(2, N) if N % d == 0]
    for d in divs:
        cs = [
            x for x in range(1, N)
            if x != d
            and math.gcd(x, N) >= d
            and math.gcd(x - d if d <= x else d - x, N) >= d
        ]
        if len(cs) < 4:
            continue
        stream.append(None)  # root branch for this divisor
        def dfs(dep: int, l: list[int], xs: list[int]):
            for idx, x in enumerate(xs):
                l_next = [x] + l
                if dep == 0:
                    w = get_witness(N, l_next)
                    assert w is not None, f"Valid 6-set found at N={N}, d={d}, l={l_next}"
                    stream.append(tuple(w))
                else:
                    w = get_witness(N, l_next)
                    if w is not None:
                        stream.append(tuple(w))
                    else:
                        stream.append(None)
                        xs_next = [y for y in xs[idx + 1:] if math.gcd(y - x, N) >= d]
                        dfs(dep - 1, l_next, xs_next)
        dfs(3, [d], cs)
    return stream

def emit_cert_file(filename: str, ns_name: str, moduli: list[int]):
    raw_d1 = {}
    raw_divs = {}
    freq = Counter()
    for N in moduli:
        s1 = gen_raw_d1(N)
        s2 = gen_raw_divs(N)
        raw_d1[N] = s1
        raw_divs[N] = s2
        for item in s1:
            if item is not None:
                freq[item] += 1
        for item in s2:
            if item is not None:
                freq[item] += 1

    # Frequency-sorted witness table: index 0 is unused placeholder [], most frequent get 1, 2, 3...
    ordered = [w for w, _ in freq.most_common()]
    w_to_id = {w: idx + 1 for idx, w in enumerate(ordered)}
    wt_entries = ["[]"] + ["[" + ", ".join(map(str, w)) + "]" for w in ordered]

    lines = [
        "import MinModulusGapN6Core",
        "",
        "open Finset",
        "",
        f"namespace MinModulusGap.{ns_name}",
        "",
        "open MinModulusGap.N6Core",
        "",
        f"private def wt : List (List ℕ) := [{', '.join(wt_entries)}]",
        "",
    ]

    for N in moduli:
        enc1 = "".join(encode_num(0 if x is None else w_to_id[x]) for x in raw_d1[N])
        enc2 = "".join(encode_num(0 if x is None else w_to_id[x]) for x in raw_divs[N])
        lines.append(f'private def certD1_{N} : String := "{enc1}"')
        lines.append(f'private def certDivs_{N} : String := "{enc2}"')
        lines.append("")
        lines.append(f"private theorem hunit_{N} :")
        lines.append(f"    ∀ x : ZMod {N}, ∃ u : ZMod {N}, Nat.gcd u.val {N} = 1 ∧ u * x = ((Nat.gcd x.val {N} : ℕ) : ZMod {N}) := by")
        lines.append("  decide +kernel")
        lines.append("")
        lines.append("set_option maxRecDepth 2000000 in")
        lines.append(f"private theorem hc1_{N} : checkCertD1 {N} wt certD1_{N} = true := by decide +kernel")
        lines.append("")
        lines.append("set_option maxRecDepth 2000000 in")
        lines.append(f"private theorem hc2_{N} : checkCertDivs {N} wt certDivs_{N} = true := by decide +kernel")
        lines.append("")
        lines.append(f"theorem not_valid_{N} (A : Finset (ZMod {N})) (hcard : #A = 6) : ¬ IsValidMod A :=")
        lines.append(f"  not_isValidMod_six_of_cert (by norm_num) hunit_{N} wt certD1_{N} certDivs_{N} hc1_{N} hc2_{N} A hcard")
        lines.append("")

    lines.append(f"end MinModulusGap.{ns_name}")
    lines.append("")
    with open(filename, "w") as f:
        f.write("\n".join(lines))
    total_nodes = sum(len(raw_d1[N]) + len(raw_divs[N]) for N in moduli)
    print(f"Wrote {filename}: moduli={moduli}, total_nodes={total_nodes}, distinct_witnesses={len(ordered)}")

if __name__ == "__main__":
    emit_cert_file("MinModulusGapN6CertA.lean", "N6CertA", list(range(42, 50)))
    emit_cert_file("MinModulusGapN6CertB.lean", "N6CertB", list(range(50, 55)))
    emit_cert_file("MinModulusGapN6CertC.lean", "N6CertC", list(range(55, 60)))
