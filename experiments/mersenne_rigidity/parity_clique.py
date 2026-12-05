"""Balanced half-turn-free sets via parity-preserving difference packing.

Setting: M odd, A a half-turn-free valid n-subset of Z/2M = Z/2 x Z/M. Reducing mod M gives n
distinct residues with a colouring (parity). A is valid iff no relation vector d (d >= -1,
sum d = 0, sum d_x x = 0 mod M) is parity-preserving (sum of d over odd-coloured coordinates even).
Since M is odd, the relation lattice is 2-saturated: if 2w is a relation then so is w.

So any X in H = {sum = 0} whose pairwise differences d all satisfy
  "some d / 2^j is integral, lies in Delta or -Delta, and is parity-preserving"
injects into Z/M, giving M >= |X|.

Target (balanced bound): with both colour classes of size >= 2, find |X| >= 2^(n-1); then
2M >= 2^n, which excludes balanced sets at 2M = 2^n - 2 (the even-rigidity modulus).

Usage: python3 -I parity_clique.py n e R [M]   (first e coordinates even-coloured, the rest odd;
with M, also divide out odd factors coprime to M)
"""
import itertools
import sys
from math import gcd


MOD = 0  # if > 0: the odd part M of the modulus is fixed, so k*w in L forces w in L for gcd(k, M) = 1


def in_pm_delta_pp(w, odd):
    if not (min(w) >= -1 or max(w) <= 1):
        return False
    if sum(w[i] for i in odd) % 2 == 0:
        return True
    # e_i - e_j is never a relation mod M: the residues are distinct (half-turn-free)
    return sum(abs(c) for c in w) == 2


FULL = False  # if True: work with the index-2M lattice L_B instead of the index-M lattice L_C


def forbidden_full(d, odd):
    """d cannot lie in L_B (relations mod 2M): d = k*w with k odd, gcd(k, M) = 1, w in +-Delta minus 0
    (any parity), or d = 2^j*k*w with w parity-even."""
    if all(c == 0 for c in d):
        return True
    g = 0
    for c in d:
        g = gcd(g, abs(c))
    for k in range(1, g + 1):
        if g % k:
            continue
        kk = k
        while kk % 2 == 0:
            kk //= 2
        if MOD and gcd(kk, MOD) != 1:
            continue
        if not MOD and kk != 1:
            continue
        w = [c // k for c in d]
        if min(w) >= -1 or max(w) <= 1:
            if k % 2 == 1 or sum(w[i] for i in odd) % 2 == 0:
                return True
    return False


def forbidden(d, odd):
    if FULL:
        return forbidden_full(d, odd)
    if all(c == 0 for c in d):
        return True
    g = 0
    for c in d:
        g = gcd(g, abs(c))
    # every divisor k of g with gcd(k, M) = 1 (or k a power of 2 when M is unknown) may be divided out
    for k in range(1, g + 1):
        if g % k:
            continue
        if MOD:
            if gcd(k, MOD) != 1:
                continue
        elif k & (k - 1):
            continue
        w = [c // k for c in d]
        if in_pm_delta_pp(w, odd):
            return True
    return False


def main():
    global MOD
    n, e, R = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
    global FULL
    if len(sys.argv) > 4:
        MOD = int(sys.argv[4])
    if len(sys.argv) > 5:
        FULL = sys.argv[5] == "full"
    odd = list(range(e, n))
    pts = []
    for v in itertools.product(range(-R, R + 1), repeat=n - 1):
        last = -sum(v)
        if -R <= last <= R:
            pts.append(tuple(v) + (last,))
    N = len(pts)
    adj = [0] * N
    for i in range(N):
        for j in range(i + 1, N):
            d = tuple(a - b for a, b in zip(pts[i], pts[j]))
            if forbidden(d, odd):
                adj[i] |= 1 << j
                adj[j] |= 1 << i
    best = [[]]

    def bk(Rc, P, X):
        if P == 0 and X == 0:
            if len(Rc) > len(best[0]):
                best[0] = list(Rc)
            return
        if len(Rc) + bin(P).count("1") <= len(best[0]):
            return
        # pivot
        PX = P | X
        u, ucnt = None, -1
        m = PX
        while m:
            low = m & -m
            q = low.bit_length() - 1
            m ^= low
            c = bin(adj[q] & P).count("1")
            if c > ucnt:
                u, ucnt = q, c
        cand = P & ~adj[u]
        while cand:
            low = cand & -cand
            v = low.bit_length() - 1
            cand ^= low
            bk(Rc + [v], P & adj[v], X & adj[v])
            P &= ~low
            X |= low

    origin = pts.index(tuple([0] * n))
    bk([origin], adj[origin], 0)
    print(f"n={n} even={e} odd={n - e} R={R}: max clique = {len(best[0])}, target {2 ** n - 1 if FULL else 2 ** (n - 1)}")
    for i in sorted(best[0]):
        print("  ", pts[i])


main()
