"""Reviewer 11a, Theorem 2: over all d in S = A \\ {a,b,c} and ordered pairs (u,v) of the triple,
at most two vectors z^(d)_uv (-2 at u, +2 at v, -1 at the third, +1 at d) lie in L."""
import sys
from itertools import combinations, permutations
worst = 0; n = 0; ex = None
for line in open(sys.argv[1]):
    M, *A = map(int, line.split())
    for tri in combinations(A, 3):
        S = [x for x in A if x not in tri]; Z = 0
        for ui, vi in permutations(range(3), 2):
            wi = 3 - ui - vi
            for d in S:
                if (-2 * tri[ui] + 2 * tri[vi] - tri[wi] + d) % M == 0: Z += 1
        n += 1
        if Z > worst: worst, ex = Z, (M, A, tri)
print(sys.argv[1], "triples", n, "max Z_sup1", worst, "example", ex)
