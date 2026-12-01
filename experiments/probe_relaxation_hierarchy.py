#!/usr/bin/env python3
"""
Exact search for minimum N in Z/NZ under a hierarchy of relaxations of ValidTuple:
  L0: Dissociated (|Sigma| = 2^m)
  L1: Dissociated + level_drop (for all i, S, T avoiding i: 2*a_i + Phi(S) = Phi(T) => |T| <= |S|)
  L1b: L1 + no order-2 differences (2*(a_i - a_j) != 0 and 2*a_i != 0)
  L2: L1 + (A2 + P_{<r}) disjoint from P_{>=r} (where r = (m+1)//2)
  L3: Symmetric L1 across ALL m+1 roots g_0=0, g_1=a_1, ..., g_m=a_m
  L4: Full ValidTuple (IsValidMod)
Also checks eta (Fourier anti-correlation) on every found extremal set!
"""
import cmath
import math
from itertools import combinations

def compute_subset_sums(N, elems):
    m = len(elems)
    sums = [0] * (1 << m)
    pop = [0] * (1 << m)
    val_to_mask = {0: 0}
    for bit in range(m):
        e = elems[bit]
        step = 1 << bit
        for mask in range(step):
            s = (sums[mask] + e) % N
            if s in val_to_mask:
                return None, None, None
            val_to_mask[s] = mask | step
            sums[mask | step] = s
            pop[mask | step] = pop[mask] + 1
    return sums, pop, val_to_mask

def check_level_drop(N, elems, sums, pop, v2m):
    m = len(elems)
    for i in range(m):
        two_ai = (2 * elems[i]) % N
        bit = 1 << i
        for mask in range(1 << m):
            if mask & bit:
                continue
            target = (sums[mask] + two_ai) % N
            tmask = v2m.get(target)
            if tmask is not None:
                if (tmask & bit) != 0:
                    return False
                if pop[tmask] > pop[mask]:
                    return False
    return True

def check_no_ord2(N, elems):
    m = len(elems)
    for i in range(m):
        if (2 * elems[i]) % N == 0:
            return False
        for j in range(i + 1, m):
            if (2 * (elems[i] - elems[j])) % N == 0:
                return False
    return True

def check_sym_L1(N, elems):
    g = [0] + list(elems)
    n = len(g)
    for r in range(n):
        gr = g[r]
        diffs = [(g[j] - gr) % N for j in range(n) if j != r]
        sums, pop, v2m = compute_subset_sums(N, diffs)
        if sums is None:
            return False
        if not check_level_drop(N, diffs, sums, pop, v2m):
            return False
    return True

def is_valid_mod(N, elems):
    A = [0] + list(elems)
    n = len(A)
    target = sum(A) % N
    dp = [[0] * N for _ in range(n + 1)]
    dp[0][0] = 1
    for a in A:
        for c in range(1, n + 1):
            rp = dp[c - 1]
            rc = dp[c]
            for s in range(N):
                v = rp[s]
                if v:
                    ns = (s + a) % N
                    nv = rc[ns] + v
                    rc[ns] = 2 if nv >= 2 else nv
    return dp[n][target] == 1

def compute_eta(N, elems, sums, pop):
    m = len(elems)
    r = (m + 1) // 2
    P_low = [sums[mask] for mask in range(1 << m) if pop[mask] < r]
    two_diffs = [(2 * e) % N for e in elems]
    tot_P2 = 0.0
    tot_w = 0.0
    for k in range(1, N):
        ang = -2.0 * math.pi * k / N
        mu_abs = abs(sum(cmath.exp(1j * ang * a) for a in two_diffs))
        p_c = sum(cmath.exp(1j * ang * x) for x in P_low)
        p2 = p_c.real ** 2 + p_c.imag ** 2
        tot_P2 += p2
        tot_w += (mu_abs / m) ** 2 * p2
    return tot_w / tot_P2 if tot_P2 > 0 else 0.0

def search_m(m, N_max):
    print(f"\n================ m = {m} (n = {m+1}, 2^m = {1<<m}) ================")
    first_L1 = None
    first_L1b = None
    first_symL1 = None
    first_L4 = None

    for N in range((1 << m) + 1, N_max + 1):
        # Symmetry: fix g_0 = 0, a_1 | N (unit scaling)
        divs = [d for d in range(1, N) if N % d == 0]
        found_L1 = found_L1b = found_sym = found_L4 = None

        # Backtracking search for dissociated sets with a_1 in divs, a_1 < a_2 < ... < a_m
        def dfs(idx, start, cur_elems, sums_list, pop_list, seen_set):
            nonlocal found_L1, found_L1b, found_sym, found_L4
            if found_L4 is not None:
                return
            if idx == m:
                v2m = {sums_list[k]: k for k in range(1 << m)}
                if check_level_drop(N, cur_elems, sums_list, pop_list, v2m):
                    if found_L1 is None:
                        found_L1 = list(cur_elems)
                    if found_L1b is None and check_no_ord2(N, cur_elems):
                        found_L1b = list(cur_elems)
                    if found_sym is None and check_sym_L1(N, cur_elems):
                        found_sym = list(cur_elems)
                        if is_valid_mod(N, cur_elems):
                            found_L4 = list(cur_elems)
                return

            cand_range = divs if idx == 0 else range(start, N - (m - 1 - idx))
            step = 1 << idx
            for a in cand_range:
                if idx >= 2 and a <= cur_elems[-1]:
                    continue
                if idx >= 1 and a == cur_elems[0]:
                    continue
                # Quick check: 2*a cannot equal any already-built non-empty subset sum?
                # Wait: 2*a + 0 = Phi(T) with |T| >= 1 violates level_drop!
                two_a = (2 * a) % N
                # Check dissociation first
                new_sums = []
                ok = True
                for s in sums_list:
                    ns = (s + a) % N
                    if ns in seen_set:
                        ok = False
                        break
                    new_sums.append(ns)
                if not ok:
                    continue
                # Quick L1 pruning: 2*a cannot be in seen_set \ {0}
                if two_a != 0 and two_a in seen_set:
                    continue
                # Also no existing two_prev can equal any new sum (since |T| >= 1 > 0)
                bad = False
                for prev_a in cur_elems:
                    tp = (2 * prev_a) % N
                    if tp != 0 and tp in new_sums:
                        bad = True
                        break
                if bad:
                    continue

                cur_elems.append(a)
                new_pops = [p + 1 for p in pop_list]
                sums_list.extend(new_sums)
                pop_list.extend(new_pops)
                for ns in new_sums:
                    seen_set.add(ns)

                dfs(idx + 1, 1 if idx == 0 else a + 1, cur_elems, sums_list, pop_list, seen_set)

                for ns in new_sums:
                    seen_set.remove(ns)
                del sums_list[step:]
                del pop_list[step:]
                cur_elems.pop()
                if found_L4 is not None:
                    return

        dfs(0, 1, [], [0], [0], {0})

        if first_L1 is None and found_L1 is not None:
            s, p, _ = compute_subset_sums(N, found_L1)
            eta = compute_eta(N, found_L1, s, p)
            first_L1 = (N, found_L1, eta)
            print(f"  [L1  min N = {N:2d} ({N/(1<<m):.3f}x)] elems={found_L1} eta={eta:.4f}")
        if first_L1b is None and found_L1b is not None:
            s, p, _ = compute_subset_sums(N, found_L1b)
            eta = compute_eta(N, found_L1b, s, p)
            first_L1b = (N, found_L1b, eta)
            print(f"  [L1b min N = {N:2d} ({N/(1<<m):.3f}x)] elems={found_L1b} eta={eta:.4f}")
        if first_symL1 is None and found_sym is not None:
            s, p, _ = compute_subset_sums(N, found_sym)
            eta = compute_eta(N, found_sym, s, p)
            first_symL1 = (N, found_sym, eta)
            print(f"  [Sym min N = {N:2d} ({N/(1<<m):.3f}x)] elems={found_sym} eta={eta:.4f}")
        if first_L4 is None and found_L4 is not None:
            s, p, _ = compute_subset_sums(N, found_L4)
            eta = compute_eta(N, found_L4, s, p)
            first_L4 = (N, found_L4, eta)
            print(f"  [L4  min N = {N:2d} ({N/(1<<m):.3f}x)] elems={found_L4} eta={eta:.4f}")
            break

if __name__ == "__main__":
    search_m(2, 10)
    search_m(3, 14)
    search_m(4, 30)
    search_m(5, 62)
