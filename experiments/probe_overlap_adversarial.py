#!/usr/bin/env python3
"""
probe_overlap_adversarial.py
1. Tests non-cyclic odd-order / mixed abelian groups (e.g., Z3xZ3, Z3xZ5, Z5xZ5, Z3xZ3xZ3,
   Z5 x Z2^k, Z7 x Z2^k) to see how small |G|/2^m can get without order-2 differences
   and what avg_ov / max_ov / CS look like.
2. Tests the exact Delta = |T| - |S| distribution in Case (0,0) and compares against the
   Bollobas bound (1/16)*2^m on Delta = 0.
3. Measures the Fourier spectrum of mu = sum_i delta_{2*a_i} and P_{<=r-1} to see whether
   |mu_hat(psi)| / m is small where |P_hat(psi)| is large (anti-correlation test!).
"""

import math
import random
from collections import Counter

def group_product(mods):
    """Build addition table for Z_{m1} x Z_{m2} x ..."""
    size = 1
    for md in mods:
        size *= md
    elems = []
    for idx in range(size):
        t = []
        x = idx
        for md in reversed(mods):
            t.append(x % md)
            x //= md
        elems.append(tuple(reversed(t)))
    elem_to_idx = {e: i for i, e in enumerate(elems)}
    add = [[0] * size for _ in range(size)]
    neg = [0] * size
    for i, ei in enumerate(elems):
        neg[i] = elem_to_idx[tuple((-c) % md for c, md in zip(ei, mods))]
        for j, ej in enumerate(elems):
            add[i][j] = elem_to_idx[tuple((a + b) % md for a, b, md in zip(ei, ej, mods))]
    return size, elems, elem_to_idx, add, neg

def is_valid_group(size, add, A_idx):
    n = len(A_idx)
    target = 0
    for a in A_idx:
        target = add[target][a]
    dp = [[0] * size for _ in range(n + 1)]
    dp[0][0] = 1
    for a in A_idx:
        for c in range(1, n + 1):
            rp = dp[c - 1]
            rc = dp[c]
            for s in range(size):
                v = rp[s]
                if v:
                    ns = add[s][a]
                    nv = rc[ns] + v
                    rc[ns] = 2 if nv >= 2 else nv
    return dp[n][target] == 1

def analyze_group(label, mods, A_tuples):
    size, elems, e2i, add, neg = group_product(mods)
    A_idx = [e2i[t] for t in A_tuples]
    n = len(A_idx)
    m = n - 1
    r = m // 2
    g0 = A_idx[0]
    diffs = [add[A_idx[k + 1]][neg[g0]] for k in range(m)]
    # Check no order-2 differences
    ord2_pairs = 0
    for i in range(m):
        for j in range(i + 1, m):
            d = add[diffs[i]][neg[diffs[j]]]
            if add[d][d] == 0:
                ord2_pairs += 1

    pop = [0] * (1 << m)
    ssum = [0] * (1 << m)
    for mask in range(1, 1 << m):
        lsb = mask & -mask
        bit = lsb.bit_length() - 1
        prev = mask ^ lsb
        pop[mask] = pop[prev] + 1
        ssum[mask] = add[ssum[prev]][diffs[bit]]

    D_maps = []
    for i in range(m):
        mp = {}
        two_ai = add[diffs[i]][diffs[i]]
        bit_i = 1 << i
        for mask in range(1 << m):
            if not (mask & bit_i) and pop[mask] <= r - 1:
                val = add[two_ai][ssum[mask]]
                mp[val] = mask
        D_maps.append(mp)

    c11 = c10 = c01 = c00 = 0
    delta_hist = Counter()
    pair_ovs = []
    for i in range(m):
        Di = D_maps[i]
        bit_i = 1 << i
        for j in range(i + 1, m):
            Dj = D_maps[j]
            bit_j = 1 << j
            ov = 0
            for val, maskS in Di.items():
                maskT = Dj.get(val)
                if maskT is not None:
                    ov += 1
                    j_in_S = bool(maskS & bit_j)
                    i_in_T = bool(maskT & bit_i)
                    if j_in_S and i_in_T:
                        c11 += 1
                    elif j_in_S:
                        c10 += 1
                    elif i_in_T:
                        c01 += 1
                    else:
                        c00 += 1
                        delta_hist[pop[maskT] - pop[maskS]] += 1
            pair_ovs.append(ov)

    num_pairs = m * (m - 1) // 2
    avg_ov = (sum(pair_ovs) / num_pairs) / (1 << m)
    max_ov = max(pair_ovs) / (1 << m)
    freq = [0] * size
    for mp in D_maps:
        for val in mp:
            freq[val] += 1
    U2 = sum(1 for v in freq if v > 0)
    S1 = sum(freq)
    S2 = sum(v * v for v in freq)
    CS = (S1 * S1 / S2) / (1 << m)

    # Upper layer P_{>= r}
    P_ge = set(ssum[mask] for mask in range(1 << m) if pop[mask] >= r)
    disj = all(freq[x] == 0 for x in P_ge)

    # Delta distribution in Case (0,0)
    d0 = delta_hist[0] / (num_pairs * (1 << m))
    d_ne0 = (c00 - delta_hist[0]) / (num_pairs * (1 << m))
    c10_01 = (c10 + c01) / (num_pairs * (1 << m))

    print(f"{label:<24} | |G|={size:<4} ({size/(1<<m):.3f}) | ord2={ord2_pairs:<2} | disj={str(disj):<5} "
          f"| avg_ov={avg_ov:.4f} max={max_ov:.4f} | c10+01={c10_01:.4f} d0={d0:.4f} d!=0={d_ne0:.4f} "
          f"| U2={U2/(1<<m):.3f} CS={CS:.3f} (P+U2)={(len(P_ge)+U2)/(1<<m):.3f}")

def fourier_anticorrelation_zmod(label, N, A):
    """Check correlation between |mu_hat(psi)|^2 and |P_hat(psi)|^2 for psi != 0."""
    n = len(A)
    m = n - 1
    r = m // 2
    g0 = A[0]
    diffs = [(A[k + 1] - g0) % N for k in range(m)]
    two_diffs = [(2 * d) % N for d in diffs]

    # P_low = {Phi(S) : |S| <= r - 1}
    pop = [0] * (1 << m)
    ssum = [0] * (1 << m)
    for mask in range(1, 1 << m):
        lsb = mask & -mask
        bit = lsb.bit_length() - 1
        prev = mask ^ lsb
        pop[mask] = pop[prev] + 1
        ssum[mask] = (ssum[prev] + diffs[bit]) % N
    P_low = [ssum[mask] for mask in range(1 << m) if pop[mask] <= r - 1]
    P_len = len(P_low)

    # For each k = 1..N-1, compute |mu_hat(k)|^2 and |P_hat(k)|^2
    # Also compute unweighted sum_{k!=0} |mu_hat(k)|^2 * |P_hat(k)|^2
    # vs uniform benchmark (N * m - m^2)/(N - 1) * (N * P_len - P_len^2)
    tot_prod = 0.0
    max_mu_ratio = 0.0
    weighted_mu_ratio_num = 0.0
    weighted_mu_ratio_den = 0.0
    top_modes = []
    for k in range(1, N):
        ang_step = -2.0 * math.pi * k / N
        mre = sum(math.cos(ang_step * a) for a in two_diffs)
        mim = sum(math.sin(ang_step * a) for a in two_diffs)
        mu2 = mre * mre + mim * mim
        pre = sum(math.cos(ang_step * x) for x in P_low)
        pim = sum(math.sin(ang_step * x) for x in P_low)
        p2 = pre * pre + pim * pim
        tot_prod += mu2 * p2
        ratio = mu2 / (m * m)
        if ratio > max_mu_ratio:
            max_mu_ratio = ratio
        weighted_mu_ratio_num += ratio * p2
        weighted_mu_ratio_den += p2
        top_modes.append((mu2 * p2, k, math.sqrt(mu2) / m, math.sqrt(p2) / P_len))

    # Effective weighted average of |mu_hat(psi)|^2 / m^2 weighted by |P_hat(psi)|^2
    eff_mu2 = weighted_mu_ratio_num / weighted_mu_ratio_den if weighted_mu_ratio_den else 0.0
    # Convolution L2 norm squared = (1/N) * (m^2 * P_len^2 + tot_prod)
    conv_S2 = (m * m * P_len * P_len + tot_prod) / N
    conv_CS = ((m * P_len) ** 2 / conv_S2) / (1 << m)
    top_modes.sort(reverse=True)
    t0 = top_modes[0]
    print(f"{label:<22} | N={N:<4} ({N/(1<<m):.3f}) | max|mu|/m={math.sqrt(max_mu_ratio):.3f} "
          f"| P-wtd(|mu|^2/m^2)={eff_mu2:.4f} (rand~{1/m:.4f}) "
          f"| conv_CS={conv_CS:.3f} | top_k={t0[1]} (|mu|/m={t0[2]:.2f}, |P|/|P0|={t0[3]:.2f})")

def main():
    print("=== 1. Non-Cyclic Abelian Groups (Mixed & Odd-Order) ===")
    # G = Z5 x Z2^(m-2): {0, (1,0), (2,0)? No, for Z5 valid 3-set is {0,1,3}? Wait: in Z5, {0,1,3}:
    # 0+1+3=4; 2*0+3=3, 2*1+0=2, 2*1+3=0, 2*3+0=1, 2*3+1=2, 3*0=0, 3*1=3, 3*3=4 -> 3*3=4! Invalid!
    # For Z7: {0, 1, 3} is valid (n=3, |G|=7). Lifting to Z7 x Z2^k gives |G| = 7 * 2^k = (7/4)*2^m!
    for k in [1, 2, 3, 4, 5]:
        mods = [7] + [2] * k
        A = [(0,) * (k + 1), (1,) + (0,) * k, (3,) + (0,) * k]
        for j in range(k):
            v = [0] * (k + 1)
            v[j + 1] = 1
            A.append(tuple(v))
        if k <= 3:
            size, elems, e2i, add, neg = group_product(mods)
            assert is_valid_group(size, add, [e2i[t] for t in A])
        analyze_group(f"Z7 x Z2^{k} (n={k+3})", mods, A)

    # G = Z3 x Z3 (|G|=9, odd, n=4? Wait: 2^3=8 < 9, check if Z3xZ3 has valid 4-set!)
    size, elems, e2i, add, neg = group_product([3, 3])
    found_z3z3 = None
    for i in range(1, 9):
        for j in range(i + 1, 9):
            for l in range(j + 1, 9):
                if is_valid_group(size, add, [0, i, j, l]):
                    found_z3z3 = [elems[0], elems[i], elems[j], elems[l]]
                    break
            if found_z3z3: break
        if found_z3z3: break
    print(f"Z3 x Z3 valid 4-set exists? {found_z3z3}")

    # G = Z3 x Z5 (|G|=15, odd, n=4 -> |G|/2^3 = 1.875)
    size, elems, e2i, add, neg = group_product([3, 5])
    found = None
    for i in range(1, 15):
        for j in range(i + 1, 15):
            for l in range(j + 1, 15):
                if is_valid_group(size, add, [0, i, j, l]):
                    found = [elems[0], elems[i], elems[j], elems[l]]
                    break
            if found: break
        if found: break
    if found:
        analyze_group("Z3 x Z5 (n=4)", [3, 5], found)

    # G = Z3 x Z3 x Z3 (|G|=27, odd, n=5 -> |G|/2^4 = 1.6875!)
    # Check if Z3^3 has a valid 5-set! Try {0, e1, e2, e3, e1+e2+e3} or random search
    size, elems, e2i, add, neg = group_product([3, 3, 3])
    cands = [
        [(0,0,0), (1,0,0), (0,1,0), (0,0,1), (1,1,1)],
        [(0,0,0), (1,0,0), (0,1,0), (0,0,1), (2,2,2)],
        [(0,0,0), (1,0,0), (0,1,0), (0,0,1), (1,1,2)],
    ]
    found_27 = None
    for C in cands:
        if is_valid_group(size, add, [e2i[t] for t in C]):
            found_27 = C
            break
    if not found_27:
        rng = random.Random(42)
        for _ in range(5000):
            s = [0] + rng.sample(range(1, 27), 4)
            if is_valid_group(size, add, s):
                found_27 = [elems[i] for i in s]
                break
    if found_27:
        analyze_group("Z3^3 (n=5, |G|=27)", [3, 3, 3], found_27)
    else:
        print("Z3^3 valid 5-set not found in 5000 samples")

    # G = Z5 x Z5 (|G|=25, odd, n=5 -> |G|/2^4 = 1.5625!)
    size, elems, e2i, add, neg = group_product([5, 5])
    found_25 = None
    rng = random.Random(42)
    for _ in range(5000):
        s = [0] + rng.sample(range(1, 25), 4)
        if is_valid_group(size, add, s):
            found_25 = [elems[i] for i in s]
            break
    if found_25:
        analyze_group("Z5^2 (n=5, |G|=25)", [5, 5], found_25)
    else:
        print("Z5^2 valid 5-set not found in 5000 samples")

    print("\n=== 2. Fourier Anti-Correlation Test: |mu_hat(psi)|^2 weighted by |P_hat(psi)|^2 ===")
    nmin_map = {4: 12, 5: 28, 6: 60, 7: 124, 8: 248, 9: 504, 10: 1016, 11: 2040}
    for n in range(4, 11):
        m = n - 1
        N = nmin_map[n]
        A = [0] + [(1 << k) - 1 for k in range(1, m + 1)]
        fourier_anticorrelation_zmod(f"Fonollosa n={n} m={m}", N, A)
    for n, p in [(5, 31), (7, 127), (9, 509)]:
        m = n - 1
        A = [0] + [(1 << k) - 1 for k in range(1, m + 1)]
        fourier_anticorrelation_zmod(f"PrimeFon n={n} p={p}", p, A)
    fourier_anticorrelation_zmod("n=5 N=28 #3", 28, [0, 1, 8, 10, 24])
    fourier_anticorrelation_zmod("n=5 N=28 #4", 28, [0, 1, 8, 12, 14])

if __name__ == "__main__":
    main()
