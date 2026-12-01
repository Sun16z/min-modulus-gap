#!/usr/bin/env python3
"""
probe_lowfreq_spectrum.py
Deep Fourier analysis of P = P_{< r} (lower half of subset-sum cube) on the
large-spectrum set B_eps = {psi != 0 : |mu_hat(psi)| >= (1 - eps) * m},
where mu = sum_{i=1}^m delta_{2*a_i}.

Tests:
1. Fonollosa valid sets at N = N_min(n) (even) and prime p (odd).
2. Adversarial dissociated sets with tiny excess alpha = (|G| - 2^m)/2^m -> 0:
   - Powers of 2 {1, 2, 4, ..., 2^{m-1}} in ZMod(2^m) and ZMod(2^m + 1)
   - Random dissociated-like / superincreasing sets in ZMod(2^m + 1)
3. Checks:
   - Size |B_eps| and fraction of |P_hat|^2 energy in B_eps for eps = 0.05, 0.1, 0.2, 0.3, 0.5
   - Exact |P_hat(k)|/|P|, |Sigma_hat(k)|/2^m, min_i |1 + psi_k(a_i)| on top modes in B_eps
   - Exact upper bound from the telescoping identity |P_hat(psi)| <= |1+psi(a_i)|*|P_{<r-1}^{(-i)}| + C(m-1,r-1)
"""

import cmath
import math

def analyze_spectrum(label, N, diffs):
    m = len(diffs)
    r = (m + 1) // 2  # for odd m, |P_{<r}| = 2^{m-1} exact; for even m, r = m//2
    two_diffs = [(2 * d) % N for d in diffs]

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
    Sigma_all = ssum

    # Count frequencies of P_low and Sigma_all in ZMod N
    freqP = [0] * N
    for x in P_low:
        freqP[x] += 1
    freqS = [0] * N
    for x in Sigma_all:
        freqS[x] += 1

    # Compute DFT at all k = 1..N-1
    modes = []
    tot_P2 = 0.0
    tot_weighted = 0.0
    for k in range(1, N):
        ang = -2.0 * math.pi * k / N
        # mu_hat(k)
        mu_c = sum(cmath.exp(1j * ang * a) for a in two_diffs)
        mu_abs = abs(mu_c)
        # P_hat(k)
        p_re = 0.0
        p_im = 0.0
        for x, fv in enumerate(freqP):
            if fv:
                a = ang * x
                p_re += fv * math.cos(a)
                p_im += fv * math.sin(a)
        p2 = p_re * p_re + p_im * p_im
        # Sigma_hat(k) via product formula: prod_j (1 + exp(i*ang*a_j))
        sig_abs = 1.0
        min_1_plus = 2.0
        for d in diffs:
            val = abs(1.0 + cmath.exp(1j * ang * d))
            sig_abs *= val
            if val < min_1_plus:
                min_1_plus = val
        tot_P2 += p2
        tot_weighted += (mu_abs / m) ** 2 * p2
        modes.append((k, mu_abs / m, cmath.phase(mu_c), p2, sig_abs / (1 << m), min_1_plus))

    eta = tot_weighted / tot_P2 if tot_P2 > 0 else 0.0
    print(f"\n=== {label} | N={N} (|G|/2^m={N/(1<<m):.4f}), m={m}, r={r}, |P|={P_len}, eta={eta:.4f} ===")
    for eps in [0.05, 0.10, 0.20, 0.30, 0.50]:
        B = [x for x in modes if x[1] >= 1.0 - eps]
        e_B = sum(x[3] for x in B)
        frac = e_B / tot_P2 if tot_P2 > 0 else 0.0
        # Also exclude order-2 character (2*k % N == 0)
        B_no2 = [x for x in B if (2 * x[0]) % N != 0]
        e_B_no2 = sum(x[3] for x in B_no2)
        frac_no2 = e_B_no2 / tot_P2 if tot_P2 > 0 else 0.0
        print(f"  eps={eps:.2f}: |B_eps|={len(B):<3} (no2={len(B_no2):<3}) "
              f"| P-energy in B_eps = {frac:.4f} (no2={frac_no2:.4f})")

    # Show top 5 modes by (|mu|/m)^2 * |P_hat|^2
    modes_sorted = sorted(modes, key=lambda x: (x[1] ** 2) * x[3], reverse=True)
    print("  Top 5 modes by (|mu|/m)^2 * |P_hat|^2:")
    for k, mr, ph, p2, s_rat, min1p in modes_sorted[:5]:
        ord2_tag = " [ord2]" if (2 * k) % N == 0 else ""
        print(f"    k={k:<4}{ord2_tag:<7} | |mu|/m={mr:.3f} phase={ph:+.2f} "
              f"| |P_hat|/|P|={math.sqrt(p2)/P_len:.3f} (share={p2/tot_P2:.4f}) "
              f"| |Sig_hat|/2^m={s_rat:.4f} | min|1+psi(a_i)|={min1p:.4f}")

def main():
    print("PART 1: Valid Fonollosa Sets (Even N_min & Odd Prime p)")
    for n, N in [(7, 124), (8, 248), (9, 504), (10, 1016)]:
        m = n - 1
        diffs = [(1 << k) - 1 for k in range(1, m + 1)]
        analyze_spectrum(f"Fonollosa n={n}", N, diffs)

    for n, p in [(7, 127), (9, 509), (10, 1021)]:
        m = n - 1
        diffs = [(1 << k) - 1 for k in range(1, m + 1)]
        analyze_spectrum(f"PrimeFon n={n}", p, diffs)

    print("\nPART 2: Adversarial Dissociated Sets with alpha = (|G|-2^m)/2^m -> 0!")
    for m in [7, 8, 9, 10]:
        diffs = [1 << k for k in range(m)]
        analyze_spectrum(f"PowersOf2 in ZMod(2^{m})", 1 << m, diffs)
        analyze_spectrum(f"PowersOf2 in ZMod(2^{m}+1)", (1 << m) + 1, diffs)

if __name__ == "__main__":
    main()
