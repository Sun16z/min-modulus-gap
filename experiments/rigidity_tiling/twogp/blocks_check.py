"""Round 9 check: split anchor-a, direction-x fallbacks by membership of a third direction y on each side.
F00 = F11 (add y to both sides); F10 (y on the left only) equals R(2x-y) = |B ∩ (B + 2x - y)|; F01 (y on the right only)
is the shift 2x + y.  Also z1 + z2 - z3 obstruction arithmetic."""
import itertools, random, sys
from itertools import combinations, combinations_with_replacement as cr

def valid(A, M):
    t = sum(A) % M; s = len(A)
    return all(sum(T) % M != t or sorted(T) == sorted(A) for T in cr(A, s))

def check(A, M):
    s = len(A); bad = 0; tested = 0
    for ai in range(s):
        D = [(A[i] - A[ai]) % M for i in range(s) if i != ai]; m = len(D)
        sums = {}
        for mask in range(1 << m):
            sums[sum(D[i] for i in range(m) if mask >> i & 1) % M] = mask
        for xi, yi in itertools.permutations(range(m), 2):
            x, y = D[xi], D[yi]; F = {(0, 0): 0, (0, 1): 0, (1, 0): 0, (1, 1): 0}
            for mask in range(1 << m):
                if mask >> xi & 1: continue
                v = (sum(D[i] for i in range(m) if mask >> i & 1) - x) % M
                if v in sums:
                    T = sums[v]; F[(mask >> yi & 1, T >> yi & 1)] += 1
            rest = [D[i] for i in range(m) if i not in (xi, yi)]
            B = set()
            for r in range(len(rest) + 1):
                for c in combinations(rest, r): B.add(sum(c) % M)
            R = lambda t: len(B & {(e + t) % M for e in B})
            tested += 1
            if F[(0, 0)] != F[(1, 1)] or F[(1, 0)] != R(2 * x - y) or F[(0, 1)] != R(2 * x + y): bad += 1
    return tested, bad

random.seed(1)
cases = [((1, 2, 4, 8, 16, 32), 63), ((0, 1, 3, 20, 30), 35), ((0, 1, 3, 44, 62, 75), 83)]
M = 89
while len(cases) < 8:
    A = tuple(sorted([0] + random.sample(range(1, M), 5)))
    if valid(A, M): cases.append((A, M))
for A, M in cases:
    print(A, M, "tested %d, mismatches %d" % check(A, M))
z1, z2, z3 = (2, 1, -2, -1), (1, -2, 2, -1), (2, -2, -1, 1)
print("z1+z2-z3 =", tuple(a + b - c for a, b, c in zip(z1, z2, z3)))
