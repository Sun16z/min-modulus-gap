#!/usr/bin/env python3
"""
Step 2: Numerical probe for M_r and multi-direction double-shift union
U = union_i (2*a_i + P_{<= r-2}^{(i)}) in finite abelian groups.
Tests Fonollosa's construction, Z/3Z x (Z/2Z)^(n-2), Conway-Guy-like sets,
and random no-2-torsion valid/near-valid sets for n = 4..13.
"""
import random
from itertools import combinations

def subset_sums_by_size(elems, add_fn, zero):
    """Return dict: mask -> (sum, popcount), and list of sets P_k."""
    m = len(elems)
    sums = [zero] * (1 << m)
    pop = [0] * (1 << m)
    for bit in range(m):
        e = elems[bit]
        step = 1 << bit
        for mask in range(step):
            sums[mask | step] = add_fn(sums[mask], e)
            pop[mask | step] = pop[mask] + 1
    return sums, pop

def analyze_set(name, elems, add_fn, zero, group_order):
    m = len(elems)
    sums, pop = subset_sums_by_size(elems, add_fn, zero)
    P = set(sums)
    distinct = (len(P) == (1 << m))
    r = m // 2 + 1  # middle threshold: |P_{>= r-1}| >= 0.5 * 2^m

    P_ge = {sums[mask] for mask in range(1 << m) if pop[mask] >= r - 1}
    P_lt = {sums[mask] for mask in range(1 << m) if pop[mask] < r - 1}

    # Build U_2 = union_i (2*a_i + P_{<= r-2}^{(i)})
    pieces = []
    U2 = set()
    for i in range(m):
        two_ai = add_fn(elems[i], elems[i])
        bit = 1 << i
        piece = set()
        for mask in range(1 << m):
            if (mask & bit) == 0 and pop[mask] <= r - 2:
                piece.add(add_fn(two_ai, sums[mask]))
        pieces.append(piece)
        U2 |= piece

    # Also build M_r^{(2,2)} = U2 union {2*a_i + 2*a_j + P_{<= r-4}^{(i,j)}} union {3*a_i + P_{<= r-3}^{(i)}}
    U_ext = set(U2)
    if r >= 3:
        for i in range(m):
            three_ai = add_fn(add_fn(elems[i], elems[i]), elems[i])
            bit = 1 << i
            for mask in range(1 << m):
                if (mask & bit) == 0 and pop[mask] <= r - 3:
                    U_ext.add(add_fn(three_ai, sums[mask]))

    # Check pairwise overlaps among pieces
    total_piece_size = sum(len(p) for p in pieces)
    avg_piece = total_piece_size / m / (1 << m)
    overlap_sum = 0
    max_overlap = 0
    for i in range(m):
        for j in range(i + 1, m):
            ov = len(pieces[i] & pieces[j])
            overlap_sum += ov
            if ov > max_overlap:
                max_overlap = ov
    avg_overlap_ratio = (overlap_sum / (m * (m - 1) / 2)) / (1 << m) if m > 1 else 0.0

    # Second moment (Cauchy-Schwarz) lower bound on |U2|
    from collections import Counter
    freq = Counter()
    for p in pieces:
        for x in p:
            freq[x] += 1
    s1 = sum(freq.values())
    s2 = sum(v * v for v in freq.values())
    cs_lb = (s1 * s1 / s2) / (1 << m) if s2 > 0 else 0.0

    disjoint_U2 = (len(U2 & P_ge) == 0)
    disjoint_Uext = (len(U_ext & P_ge) == 0)
    lb_U2 = (len(P_ge) + len(U2)) / (1 << m)
    lb_Uext = (len(P_ge) + len(U_ext)) / (1 << m)

    print(
        f"{name:32s} | m={m:2d} | |G|/2^m={group_order/(1<<m):5.3f} | dist={str(distinct):5s} | "
        f"|P_ge|/2^m={len(P_ge)/(1<<m):.3f} | |U2|/2^m={len(U2)/(1<<m):.3f} (CS={cs_lb:.3f}) | "
        f"|Uext|/2^m={len(U_ext)/(1<<m):.3f} | disj={str(disjoint_U2):5s} | "
        f"(P_ge+U2)/2^m={lb_U2:.3f} | avg_ov={avg_overlap_ratio:.3f}"
    )

def main():
    print("=== 1. Fonollosa construction {2^k - 1 : 1 <= k <= m} at N = N_min(m+1) ===")
    for n in range(4, 13):
        m = n - 1
        Nmin = (1 << n) - (1 << (n.bit_length() - 1))
        elems = [(1 << k) - 1 for k in range(1, m + 1)]
        analyze_set(f"Fonollosa n={n} mod {Nmin}", elems, lambda a, b, N=Nmin: (a + b) % N, 0, Nmin)

    print("\n=== 2. Sharp non-elem-2 group G = Z/3Z x (Z/2Z)^(m-1), |G| = 1.5 * 2^m ===")
    for n in range(4, 12):
        m = n - 1
        # Represent elements as (x in Z/3Z, mask in (Z/2Z)^(m-1))
        elems = [(1, 0)] + [(0, 1 << k) for k in range(m - 1)]
        add_fn = lambda a, b: ((a[0] + b[0]) % 3, a[1] ^ b[1])
        analyze_set(f"Z/3 x (Z/2)^{m-1} (has 2-tors)", elems, add_fn, (0, 0), 3 * (1 << (m - 1)))

    print("\n=== 3. No-2-torsion cyclic sets near 2^m (odd N = 2^m + gap) ===")
    for m in [5, 7, 9, 11]:
        N = (1 << m) + 1
        elems = [1 << k for k in range(m)]
        analyze_set(f"Powers2 mod {N} (invalid)", elems, lambda a, b, N=N: (a + b) % N, 0, N)

    print("\n=== 4. Searching smallest |U2|/2^m among valid/distinct-sum odd-order cyclic sets ===")
    rng = random.Random(42)
    for m in [5, 6, 7, 8]:
        best = None
        for N in [int(1.6 * (1 << m)) | 1, int(1.8 * (1 << m)) | 1, (1 << (m + 1)) - 1]:
            for _ in range(300):
                # Try geometric-ish or random distinct-sum sets
                elems = [1]
                for _ in range(m - 1):
                    elems.append(rng.randrange(2, N))
                if len(set(elems)) < m:
                    continue
                sums, pop = subset_sums_by_size(elems, lambda a, b, N=N: (a + b) % N, 0)
                if len(set(sums)) != (1 << m):
                    continue
                r = m // 2 + 1
                P_ge = {sums[mask] for mask in range(1 << m) if pop[mask] >= r - 1}
                U2 = set()
                for i in range(m):
                    two_ai = (2 * elems[i]) % N
                    bit = 1 << i
                    for mask in range(1 << m):
                        if (mask & bit) == 0 and pop[mask] <= r - 2:
                            U2.add((two_ai + sums[mask]) % N)
                if len(U2 & P_ge) == 0:
                    ratio = (len(P_ge) + len(U2)) / (1 << m)
                    if best is None or ratio < best[0]:
                        best = (ratio, N, elems)
        if best is not None:
            ratio, N, elems = best
            analyze_set(f"MinRandValid m={m} N={N}", elems, lambda a, b, N=N: (a + b) % N, 0, N)

if __name__ == "__main__":
    main()
