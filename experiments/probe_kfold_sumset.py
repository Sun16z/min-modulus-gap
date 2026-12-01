#!/usr/bin/env python3
"""
probe_kfold_sumset.py
Numerical and structural test of the k-fold high-multiplicity sumset packing:
  Q_k = { 2 * Phi(T) : |T| = k }  (subset of k * A_2, exact size C(m, k) in odd-order G)
  P'_k = { Phi(S) : |S| <= r + 1 - 2*k }  where r = m // 2
  Q_k + P'_k subset HighMultSums(g, r), strictly disjoint from UpperLayer(g, r)!

Measures for k = 1, 2, ..., floor(r/2):
- |Q_k| vs C(m, k)
- |P'_k| / 2^m
- |Q_k + P'_k| / 2^m
- Expansion / doubling ratio |Q_k + P'_k| / |P'_k|
- Packing total (|UpperLayer| + |Q_k + P'_k|) / 2^m and disjointness check
across Fonollosa (even N_min), Prime cyclic (odd p), and adversarial PowersOf2 in ZMod(2^m + 1).
"""

import math

def probe_kfold(label, N, diffs, max_k=None):
    m = len(diffs)
    r = m // 2
    if max_k is None:
        max_k = (r + 1) // 2

    pop = [0] * (1 << m)
    ssum = [0] * (1 << m)
    for mask in range(1, 1 << m):
        lsb = mask & -mask
        bit = lsb.bit_length() - 1
        prev = mask ^ lsb
        pop[mask] = pop[prev] + 1
        ssum[mask] = (ssum[prev] + diffs[bit]) % N

    Upper = set(ssum[mask] for mask in range(1 << m) if pop[mask] >= r)
    print(f"\n=== {label} | m={m}, N={N} (|G|/2^m={N/(1<<m):.4f}), r={r}, |Upper|/2^m={len(Upper)/(1<<m):.4f} ===")
    print(f"  {'k':<2} | {'b=r+1-2k':<8} | {'|Q_k|':<6} {'C(m,k)':<6} | {'|P_b|/2^m':<9} | {'|Q+P|/2^m':<9} | {'|Q+P|/|P|':<9} | {'(U+Q+P)/2^m':<11} | disj")

    for k in range(1, max_k + 1):
        b = r + 1 - 2 * k
        if b < 0:
            break
        Q = set((2 * ssum[mask]) % N for mask in range(1 << m) if pop[mask] == k)
        P = set(ssum[mask] for mask in range(1 << m) if pop[mask] <= b)
        # Compute sumset Q + P via bitset or direct set (N <= 17000 so fast!)
        # Using Python int bitset for ultra-fast sumset computation!
        P_bits = 0
        for x in P:
            P_bits |= (1 << x)
        full_mask = (1 << N) - 1
        sum_bits = 0
        for q in Q:
            # circular shift P_bits by q mod N
            shifted = ((P_bits << q) | (P_bits >> (N - q))) & full_mask if q > 0 else P_bits
            sum_bits |= shifted
        QP_size = bin(sum_bits).count('1')
        # Check disjointness with Upper
        U_bits = 0
        for u in Upper:
            U_bits |= (1 << u)
        disj = ((sum_bits & U_bits) == 0)
        ov_U = bin(sum_bits & U_bits).count('1')
        cmk = math.comb(m, k)
        ratio = QP_size / len(P) if P else 0.0
        pack = (len(Upper) + QP_size) / (1 << m)
        print(f"  {k:<2} | {b:<8} | {len(Q):<6} {cmk:<6} | {len(P)/(1<<m):<9.4f} | {QP_size/(1<<m):<9.4f} | {ratio:<9.3f} | {pack:<11.4f} | {disj} (ov={ov_U})")

def main():
    nmin = {6: 124, 8: 504, 10: 2040, 12: 8184, 14: 32760}
    for m in [6, 8, 10, 12]:
        diffs = [(1 << j) - 1 for j in range(1, m + 1)]
        probe_kfold(f"Fonollosa m={m}", nmin[m], diffs)

    for m, p in [(6, 127), (8, 509), (10, 2039), (12, 8191)]:
        diffs = [(1 << j) - 1 for j in range(1, m + 1)]
        probe_kfold(f"PrimeFon m={m} p={p}", p, diffs)

    for m in [6, 8, 10, 12]:
        diffs = [1 << j for j in range(m)]
        probe_kfold(f"PowersOf2 Z(2^{m}+1)", (1 << m) + 1, diffs)

if __name__ == "__main__":
    main()
