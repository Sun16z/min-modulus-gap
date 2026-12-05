"""Search for an Omega-clique of size M = 2^s - 1 (see omega_clique.py).

Such a clique must be a complete residue system for every lattice L of index M that avoids
Omega, in particular for the binary lattice L_B = {e in H : sum e_i 2^i = 0 mod M}. So we pick,
for each residue r mod M, one representative e_r in H (inside a box |e_i| <= R) with
sum_i e_r[i] 2^i = r, such that all pairwise differences lie in Omega.

Omega membership: v = 0, or with nu = 2-adic valuation of gcd(v): min(v) >= -2^nu or
max(v) <= 2^nu.

Usage: python3 -I omega_transversal.py s R
"""
import itertools
import sys
from math import gcd


def nu2(n):
    k = 0
    while n % 2 == 0:
        n //= 2
        k += 1
    return k


def in_omega_old(v):
    g = 0
    for c in v:
        g = gcd(g, abs(c))
    if g == 0:
        return True
    t = 1 << nu2(g)
    return min(v) >= -t or max(v) <= t


KS = []

def in_omega(v):
    if all(c == 0 for c in v):
        return True
    for k in KS:
        if all(c % k == 0 for c in v):
            w = [c // k for c in v]
            if min(w) >= -1 or max(w) <= 1:
                return True
    return False


def main():
    s = int(sys.argv[1])
    R = int(sys.argv[2])
    M = (1 << s) - 1
    KS.extend(k for k in range(1, 4 * R + 2) if gcd(k, M) == 1)
    cand = [[] for _ in range(M)]
    for v in itertools.product(range(-R, R + 1), repeat=s - 1):
        last = -sum(v)
        if -R <= last <= R:
            e = tuple(v) + (last,)
            r = sum(c << i for i, c in enumerate(e)) % M
            cand[r].append(e)
    allp = [e for r in range(M) for e in cand[r]]
    pos = {e: i for i, e in enumerate(allp)}
    n = len(allp)
    print(f"s={s} R={R}: {n} points, candidates per residue min {min(map(len, cand))}", flush=True)
    adj = [0] * n
    for i in range(n):
        a = allp[i]
        m = 0
        for j in range(n):
            if i != j:
                b = allp[j]
                if in_omega(tuple(x - y for x, y in zip(a, b))):
                    m |= 1 << j
        adj[i] = m
    resmask = [0] * M
    for r in range(M):
        for e in cand[r]:
            resmask[r] |= 1 << pos[e]
    sys.setrecursionlimit(10000)
    best = [0]
    sol = []

    def bt(allowed, left, chosen):
        if len(chosen) > best[0]:
            best[0] = len(chosen)
        if not left:
            sol.append(list(chosen))
            return True
        # pick residue with fewest allowed candidates
        rbest, cnt = None, None
        for r in left:
            c = bin(allowed & resmask[r]).count("1")
            if c == 0:
                return False
            if cnt is None or c < cnt:
                rbest, cnt = r, c
        m = allowed & resmask[rbest]
        left2 = [r for r in left if r != rbest]
        while m:
            low = m & -m
            i = low.bit_length() - 1
            m ^= low
            chosen.append(i)
            if bt(allowed & adj[i], left2, chosen):
                return True
            chosen.pop()
        return False

    zero = pos[tuple([0] * s)]
    ok = bt(adj[zero], [r for r in range(1, M)], [zero])
    print(f"transversal found: {ok}; best partial size {best[0]} of {M}")
    if ok:
        for i in sorted(sol[0], key=lambda i: sum(c << k for k, c in enumerate(allp[i])) % M):
            e = allp[i]
            print("  r=%3d" % (sum(c << k for k, c in enumerate(e)) % M), e)


main()
