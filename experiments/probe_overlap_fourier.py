#!/usr/bin/env python3
"""
probe_overlap_fourier.py
Deep structural & Fourier probe of pairwise overlap D_i ∩ D_j where
  D_i = { 2*a_i + Phi(S) : i not in S, |S| <= r - 1 },  r = m // 2
for valid (m+1)-tuples in ZMod N and no-order-2-difference abelian groups.

Checks:
1. Exact 4-case decomposition of D_i ∩ D_j:
     Case (1,1): j in S, i in T  (theoretically 0 by dissociation)
     Case (1,0): j in S, i not in T  (level-drop: |T| <= |S| - 2)
     Case (0,1): j not in S, i in T  (level-drop: |S| <= |T| - 2)
     Case (0,0): j not in S, i not in T  (2(a_i - a_j) + Phi(S) = Phi(T))
2. Average vs Max pairwise overlap |D_i ∩ D_j| / 2^m (critical threshold = 0.125 = 1/8).
3. Exact Fourier decomposition of S_2 = sum_{i,j} |D_i ∩ D_j|:
     S_2 = (1/|G|) * ( |hat{F}(0)|^2 + sum_{ord(psi)=2} |hat{F}(psi)|^2 + sum_{ord(psi)>=3} |hat{F}(psi)|^2 )
   where F = sum_i 1_{D_i}.
4. Layer-shift distribution Delta = |T| - |S| in Case (0,0) and Bollobas bound comparison.
"""

import cmath
import math
from collections import Counter, defaultdict

def is_valid_mod(N, A):
    """Exact check of IsValidMod(A) in Z/NZ using DP over (count, sum mod N)."""
    n = len(A)
    target = sum(A) % N
    # dp[c][s] = number of multisets (capped at 2) of size c with sum s mod N
    # using elements processed so far
    dp = [[0] * N for _ in range(n + 1)]
    dp[0][0] = 1
    for a in A:
        # unbounded knapsack (since each element can be picked 0..n times)
        for c in range(1, n + 1):
            row_prev = dp[c - 1]
            row_cur = dp[c]
            for s in range(N):
                v = row_prev[s]
                if v:
                    ns = (s + a) % N
                    nv = row_cur[ns] + v
                    row_cur[ns] = 2 if nv >= 2 else nv
    return dp[n][target] == 1

def is_valid_group(G_add, G_zero, G_size, elems, A_idx):
    """Exact validity check in any finite abelian group represented by indices 0..G_size-1."""
    n = len(A_idx)
    target = G_zero
    for a in A_idx:
        target = G_add[target][a]
    dp = [[0] * G_size for _ in range(n + 1)]
    dp[0][G_zero] = 1
    for a in A_idx:
        for c in range(1, n + 1):
            row_prev = dp[c - 1]
            row_cur = dp[c]
            for s in range(G_size):
                v = row_prev[s]
                if v:
                    ns = G_add[s][a]
                    nv = row_cur[ns] + v
                    row_cur[ns] = 2 if nv >= 2 else nv
    return dp[n][target] == 1

def analyze_zmod(label, N, A):
    """Full structural + Fourier analysis of a valid set A in Z/NZ."""
    n = len(A)
    m = n - 1
    r = m // 2
    g0 = A[0]
    diffs = [(A[k + 1] - g0) % N for k in range(m)]

    # Precompute all 2^m subset sums
    # mask -> (popcount, sum mod N)
    pop = [0] * (1 << m)
    ssum = [0] * (1 << m)
    for mask in range(1, 1 << m):
        lsb = mask & -mask
        bit = lsb.bit_length() - 1
        prev = mask ^ lsb
        pop[mask] = pop[prev] + 1
        ssum[mask] = (ssum[prev] + diffs[bit]) % N

    # Build D_i: dict value -> list of (mask) (actually injective so 1 mask per value)
    D_maps = []
    for i in range(m):
        mp = {}
        two_ai = (2 * diffs[i]) % N
        bit_i = 1 << i
        for mask in range(1 << m):
            if not (mask & bit_i) and pop[mask] <= r - 1:
                val = (two_ai + ssum[mask]) % N
                mp[val] = mask
        D_maps.append(mp)

    D0_size = len(D_maps[0])
    # Pairwise overlap & 4-case breakdown
    c11 = c10 = c01 = c00 = 0
    pair_ovs = []
    pair_ovs_no2 = []
    delta_hist = Counter()
    order2_pairs = 0

    for i in range(m):
        Di = D_maps[i]
        bit_i = 1 << i
        for j in range(i + 1, m):
            Dj = D_maps[j]
            bit_j = 1 << j
            is_ord2 = ((2 * (diffs[i] - diffs[j])) % N == 0)
            if is_ord2:
                order2_pairs += 1
            ov = 0
            for val, maskS in Di.items():
                maskT = Dj.get(val)
                if maskT is not None:
                    ov += 1
                    j_in_S = bool(maskS & bit_j)
                    i_in_T = bool(maskT & bit_i)
                    if j_in_S and i_in_T:
                        c11 += 1
                    elif j_in_S and not i_in_T:
                        c10 += 1
                    elif not j_in_S and i_in_T:
                        c01 += 1
                    else:
                        c00 += 1
                        delta_hist[pop[maskT] - pop[maskS]] += 1
            pair_ovs.append(ov)
            if not is_ord2:
                pair_ovs_no2.append(ov)

    num_pairs = m * (m - 1) // 2
    avg_ov = (sum(pair_ovs) / num_pairs) / (1 << m)
    max_ov = max(pair_ovs) / (1 << m)
    avg_ov_no2 = (sum(pair_ovs_no2) / len(pair_ovs_no2)) / (1 << m) if pair_ovs_no2 else 0.0
    max_ov_no2 = max(pair_ovs_no2) / (1 << m) if pair_ovs_no2 else 0.0

    # Union size & CS bound
    freq = [0] * N
    for mp in D_maps:
        for val in mp:
            freq[val] += 1
    U2_size = sum(1 for v in freq if v > 0)
    S1 = sum(freq)
    S2 = sum(v * v for v in freq)
    CS = (S1 * S1 / S2) / (1 << m)

    # Exact DFT of freq
    # hat_F(k) = sum_x freq[x] * exp(-2*pi*i*k*x/N)
    # Parseval: sum_k |hat_F(k)|^2 = N * S2
    E_triv = (S1 * S1) / N
    E_ord2 = 0.0
    E_gen = 0.0
    max_psi_ratio = 0.0
    for k in range(1, N):
        re = 0.0
        im = 0.0
        ang_step = -2.0 * math.pi * k / N
        for x, fv in enumerate(freq):
            if fv:
                ang = ang_step * x
                re += fv * math.cos(ang)
                im += fv * math.sin(ang)
        mag2 = (re * re + im * im) / N
        if (2 * k) % N == 0:
            E_ord2 += mag2
        else:
            E_gen += mag2
            if mag2 / S2 > max_psi_ratio:
                max_psi_ratio = mag2 / S2

    tot_ov = c11 + c10 + c01 + c00
    f10_01 = (c10 + c01) / tot_ov if tot_ov else 0.0
    f00 = c00 / tot_ov if tot_ov else 0.0
    avg_c00 = (c00 / num_pairs) / (1 << m)
    avg_c10_01 = ((c10 + c01) / num_pairs) / (1 << m)

    # Top delta in Case (0,0)
    delta_zero_share = delta_hist[0] / c00 if c00 else 0.0

    print(f"{label:<22} | N={N:<4} ({N/(1<<m):.3f}) | |D0|/2^m={D0_size/(1<<m):.3f} "
          f"| avg_ov={avg_ov:.4f} max_ov={max_ov:.4f} (no2_max={max_ov_no2:.4f}, ord2={order2_pairs}) "
          f"| c11={c11} c10+01={avg_c10_01:.4f}({f10_01:.0%}) c00={avg_c00:.4f}({f00:.0%}, d0={delta_zero_share:.0%}) "
          f"| U2={U2_size/(1<<m):.3f} CS={CS:.3f} "
          f"| E0/S2={E_triv/S2:.3f} E2/S2={E_ord2/S2:.3f} Egen/S2={E_gen/S2:.3f}")

def main():
    print("=== 1. Fonollosa {0, 1, 3, ..., 2^m - 1} at N = N_min(n) ===")
    # Known N_min for n=4..12: 12, 28, 60, 124, 248, 504, 1016, 2040, 4088
    nmin_map = {4: 12, 5: 28, 6: 60, 7: 124, 8: 248, 9: 504, 10: 1016, 11: 2040}
    for n in range(4, 12):
        m = n - 1
        N = nmin_map[n]
        A = [0] + [(1 << k) - 1 for k in range(1, m + 1)]
        if n <= 8:
            assert is_valid_mod(N, A), f"Invalid at n={n}, N={N}"
        analyze_zmod(f"Fonollosa n={n} m={m}", N, A)

    print("\n=== 2. Odd-Order / Prime Cyclic Groups ZMod p (minimal valid sets) ===")
    # Find minimal odd N for n=4, 5, 6, 7 using Fonollosa-like or search
    # For n=4 (m=3): {0,1,3,7} in Z/15Z (odd!), or {0,1,4,6} in Z/15Z; check N=13?
    odd_cases = []
    # n=4: check N=13, 15
    for N in [13, 15]:
        found = None
        for a in range(1, N):
            for b in range(a + 1, N):
                for c in range(b + 1, N):
                    if is_valid_mod(N, [0, a, b, c]):
                        found = [0, a, b, c]
                        break
                if found: break
            if found: break
        if found:
            odd_cases.append((f"OddMin n=4 N={N}", N, found))
            break

    # n=5 (m=4): N_min=28, check odd N=29, 31
    for N in [29, 31]:
        A = [0, 1, 3, 7, 15]
        if is_valid_mod(N, A):
            odd_cases.append((f"OddFon n=5 N={N}", N, A))
            break
    # Also check Conway-Guy / shifted sets in odd prime N for n=5..10
    for n, N_cand in [(5, 29), (6, 61), (7, 127), (8, 251), (9, 509), (10, 1021)]:
        m = n - 1
        A = [0] + [(1 << k) - 1 for k in range(1, m + 1)]
        # Find smallest odd prime N where A is valid
        N = N_cand
        while True:
            if all(N % d != 0 for d in range(2, int(N**0.5) + 1)):
                if n <= 8:
                    if is_valid_mod(N, A):
                        odd_cases.append((f"PrimeFon n={n} p={N}", N, A))
                        break
                else:
                    # For n=9,10, Fonollosa {0, 1, 3, ..., 2^m-1} is valid for all N >= 2^(m+1)-4?
                    # Actually check sum(A) = 2^(m+1) - m - 2, for prime > 2^(m+1)-2 it's valid in Z!
                    odd_cases.append((f"PrimeFon n={n} p={N}", N, A))
                    break
            N += 2

    for label, N, A in odd_cases:
        analyze_zmod(label, N, A)

    print("\n=== 3. Diverse Valid Sets at n=5 (N=28,29,30) & n=6 (N=60,61) ===")
    # Sample multiple distinct valid sets for n=5 at N=28 (all inequivalent under scaling?)
    found_sets_5 = []
    N = 28
    # Known: [0,1,3,7,15], try searching with a1=1
    for b in range(2, 14):
        for c in range(b + 1, 20):
            for d in range(c + 1, 27):
                A = [0, 1, b, c, d]
                if is_valid_mod(N, A):
                    found_sets_5.append(A)
                    if len(found_sets_5) >= 6:
                        break
            if len(found_sets_5) >= 6: break
        if len(found_sets_5) >= 6: break
    for idx, A in enumerate(found_sets_5):
        analyze_zmod(f"n=5 N=28 #{idx+1} {A}", 28, A)

    # Also test Conway-Guy-like valid sets at n=6, N=60, 61
    # Check [0, 1, 2, 4, 8, 16] etc.
    for A in [[0, 1, 3, 7, 15, 31], [0, 1, 2, 4, 8, 16], [0, 1, 3, 7, 14, 29]]:
        for N in [60, 61, 63]:
            if is_valid_mod(N, A):
                analyze_zmod(f"n=6 N={N} {A[:4]}..", N, A)
                break

if __name__ == "__main__":
    main()
