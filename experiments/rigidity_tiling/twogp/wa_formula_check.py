"""Check: (N/4) W_a = 5R(2x-y) + 5R(2y-x) + 4R(2x-2y) + 2R(2x) + 2R(2y) + R(2x+y) + R(2y+x),
with B = Σ(D \\ {x,y}), R(t) = |B ∩ (B+t)|, against W_a = 4 C_xy/(N/4) + 2 f_x + 2 f_y computed from the definitions."""
import random
from itertools import combinations, combinations_with_replacement as cr
def valid(A, M):
    t = sum(A) % M; return all(sum(T) % M != t or sorted(T) == sorted(A) for T in cr(A, len(A)))
def ss(D, M):
    r = {0}
    for d in D: r = r | {(v + d) % M for v in r}
    return r
random.seed(7); cases = [((1, 2, 4, 8, 16, 32), 63), ((0, 1, 3, 9, 22, 51), 87)]
assert all(valid(A, M) for A, M in cases)
while len(cases) < 7:
    M = random.choice([77, 81, 89, 93]); A = tuple(sorted([0] + random.sample(range(1, M), 5)))
    if valid(A, M): cases.append((A, M))
bad = tot = 0
for A, M in cases:
    for a in A:
        D = [(v - a) % M for v in A if v != a]; m = len(D); N = 2 ** m; S = ss(D, M)
        H = {x: {(v - x) % M for v in ss([d for d in D if d != x], M)} for x in D}
        f = {x: len(H[x] & S) / (N / 2) for x in D}
        for x, y in combinations(D, 2):
            Wa = 4 * len(H[x] & H[y]) / (N / 4) + 2 * f[x] + 2 * f[y]
            B = ss([d for d in D if d not in (x, y)], M); R = lambda t: len(B & {(e + t) % M for e in B})
            rhs = (5*R(2*x-y) + 5*R(2*y-x) + 4*R(2*x-2*y) + 2*R(2*x) + 2*R(2*y) + R(2*x+y) + R(2*y+x)) / (N / 4)
            tot += 1; bad += abs(Wa - rhs) > 1e-9
print("pairs tested", tot, "mismatches", bad)
