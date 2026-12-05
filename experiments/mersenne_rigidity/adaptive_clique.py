"""Adaptive packing for balanced half-turn-free valid sets mod 2M (M odd), one level.

Coordinates 0..e-1 are even-coloured (0 is the anchor a), e..n-1 odd-coloured. The anchored cube
at a has 2^(n-1) > M points, so some collision r = 1_S - 1_T - k e_0 lies in the relation lattice
L of C = B mod M; by validity r is parity-odd. Its shape up to the colour-class symmetry is
(es, et, os, ot) = numbers of even / odd coordinates in S and T.

For a fixed shape, X in H is a clique if every difference d = x - x' satisfies: for some j in
[-J, J], d + j*r is "forbidden" (cannot lie in L): it is 2^i * k * w with k odd coprime to M and w
in +-Delta, where w is parity-even or of the form e_p - e_q. Since r is in L, d in L would put
d + j*r in L. So |X| > M proves that this shape cannot occur.

Usage: python3 -I adaptive_clique.py n e R M [J]
"""
import itertools
import sys
from math import gcd

n, e, R, MOD = (int(x) for x in sys.argv[1:5])
J = int(sys.argv[5]) if len(sys.argv) > 5 else 3
odd = list(range(e, n))


def in_pm_delta_ok(w):
    if not (min(w) >= -1 or max(w) <= 1):
        return False
    if sum(w[i] for i in odd) % 2 == 0:
        return True
    return sum(abs(c) for c in w) == 2


def forbidden(d):
    if all(c == 0 for c in d):
        return True
    g = 0
    for c in d:
        g = gcd(g, abs(c))
    for k in range(1, g + 1):
        if g % k or gcd(k, MOD) != 1:
            continue
        w = [c // k for c in d]
        if in_pm_delta_ok(w):
            return True
    return False


def shapes():
    out = []
    for es in range(e):
        for et in range(e - es):
            for os_ in range(n - e + 1):
                for ot in range(n - e + 1 - os_):
                    if (os_ + ot) % 2 == 0:
                        continue
                    k = es + os_ - et - ot
                    if k < 0 or (k == 0 and (es, os_) < (et, ot)):
                        continue
                    if es + et + os_ + ot == 1 and k == 1:
                        continue  # r = e_b - e_a: residues distinct
                    if es + et + os_ + ot == 2 and k == 0:
                        continue  # r = e_b - e_c
                    out.append((es, et, os_, ot))
    return out


def vec(shape):
    es, et, os_, ot = shape
    r = [0] * n
    evens = list(range(1, e))
    odds = list(range(e, n))
    for i in evens[:es]:
        r[i] = 1
    for i in evens[es:es + et]:
        r[i] = -1
    for i in odds[:os_]:
        r[i] = 1
    for i in odds[os_:os_ + ot]:
        r[i] = -1
    r[0] = -sum(r)
    return r


class Done(Exception):
    pass


def max_clique(adj, N, origin, stop):
    best = [0]

    def bk(size, P, X):
        if size >= stop:
            best[0] = max(best[0], size)
            raise Done
        if P == 0:
            if X == 0 and size > best[0]:
                best[0] = size
            return
        if size + bin(P).count("1") <= best[0]:
            return
        PX = P | X
        u, uc = 0, -1
        m = PX
        while m:
            low = m & -m
            q = low.bit_length() - 1
            m ^= low
            c = bin(adj[q] & P).count("1")
            if c > uc:
                u, uc = q, c
        cand = P & ~adj[u]
        while cand:
            low = cand & -cand
            v = low.bit_length() - 1
            cand ^= low
            bk(size + 1, P & adj[v], X & adj[v])
            P &= ~low
            X |= low

    try:
        bk(1, adj[origin], 0)
    except Done:
        pass
    return best[0]


pts = []
for v in itertools.product(range(-R, R + 1), repeat=n - 1):
    last = -sum(v)
    if -R <= last <= R:
        pts.append(tuple(v) + (last,))
N = len(pts)
origin = pts.index(tuple([0] * n))
target = MOD + 1
print(f"n={n} e={e} R={R} M={MOD} J={J}: {N} points, target clique {target}", flush=True)
cache = {}
for sh in shapes():
    r = vec(sh)

    def bad(d):
        for j in range(-J, J + 1):
            dd = tuple(a + j * b for a, b in zip(d, r))
            if dd not in cache:
                cache[dd] = forbidden(dd)
            if cache[dd]:
                return True
        return False

    adj = [0] * N
    for i in range(N):
        for j2 in range(i + 1, N):
            d = tuple(a - b for a, b in zip(pts[i], pts[j2]))
            if bad(d):
                adj[i] |= 1 << j2
                adj[j2] |= 1 << i
    w = max_clique(adj, N, origin, target)
    print(f"  shape (es,et,os,ot)={sh} r={r}: clique {'>= ' + str(w) if w >= target else w} {'OK' if w >= target else 'FAIL'}", flush=True)
