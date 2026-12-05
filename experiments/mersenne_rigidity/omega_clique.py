"""Lattice view of validity at an odd modulus.

For a set A of size s, relations are vectors e in H = {e in Z^s : sum e = 0}. A is valid iff
the relation lattice L = {e in H : sum e_a a = 0 mod M} meets the simplex
Delta = {e in H : e >= -1} only in 0. If M is odd, H/L has odd order, so 2w in L forces w in L;
hence L also avoids 2^j * (Delta \\ {0}) for every j.

Let Omega = union over j of +-2^j * (Delta \\ {0}). Any X in H with X - X inside Omega u {0}
injects into H/L, so |X| <= M for every valid set modulo any odd M.

This script greedily / exhaustively searches for large such X inside a box, for small s.
Usage: python3 -I omega_clique.py s R
"""
import itertools
import sys


def in_omega(v):
    if all(c == 0 for c in v):
        return True
    for sign in (1, -1):
        w = [sign * c for c in v]
        j = 1
        while True:
            if all(c % j == 0 for c in w):
                u = [c // j for c in w]
                if min(u) >= -1:
                    return True
            else:
                break
            if j > 2 * max(abs(c) for c in w) + 2:
                break
            j *= 2
    return False


def main():
    s = int(sys.argv[1])
    R = int(sys.argv[2])
    pts = []
    for v in itertools.product(range(-R, R + 1), repeat=s - 1):
        last = -sum(v)
        if -R <= last <= R:
            pts.append(tuple(v) + (last,))
    n = len(pts)
    idx = {p: i for i, p in enumerate(pts)}
    adj = [set() for _ in range(n)]
    for i in range(n):
        for j in range(i + 1, n):
            d = tuple(a - b for a, b in zip(pts[i], pts[j]))
            if in_omega(d):
                adj[i].add(j)
                adj[j].add(i)
    # max clique by simple branch and bound (Bron-Kerbosch with pivot)
    best = []

    def bk(Rc, P, Xc):
        nonlocal best
        if not P and not Xc:
            if len(Rc) > len(best):
                best = list(Rc)
            return
        if len(Rc) + len(P) <= len(best):
            return
        u = max(P | Xc, key=lambda q: len(adj[q] & P))
        for v in list(P - adj[u]):
            bk(Rc + [v], P & adj[v], Xc & adj[v])
            P = P - {v}
            Xc = Xc | {v}

    origin = idx[tuple([0] * s)]
    bk([origin], adj[origin].copy(), set())
    print(f"s={s} box R={R}: points={n}, max Omega-clique (through 0) = {len(best)}; 2^s-1 = {2**s - 1}")
    for i in sorted(best):
        print("  ", pts[i])


main()
