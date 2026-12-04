"""Usage: python model_vs_direct.py ../s4_check.py valid5.txt valid6.txt
Cross-check: for random valid sets (cyclic), the relation-level model value
Σ_{candidate z in L} w(z) / 2^n must equal W computed directly from the definition (twogp/s4_check.py)."""
import sys, random
from fractions import Fraction as Fr
from itertools import combinations
sys.path.insert(0, '.')
from solve_w import candidates
exec(open(sys.argv[1]).read().split('stats = dict')[0])   # valid, ss, Wparts
random.seed(5)
for path, n in [(sys.argv[2], 2), (sys.argv[3], 3)]:   # dumpvalid output for s = 5, 6
    Z, Wt = candidates(n); lines = open(path).read().split('\n')[:-1]; bad = 0; tested = 0
    for line in random.sample(lines, 150):
        M, *A = map(int, line.split())
        for tri in combinations(A, 3):
            a = list(tri) + [x for x in A if x not in tri]
            model = Fr(sum(w for z, w in zip(Z, Wt) if sum(c * v for c, v in zip(z, a)) % M == 0), 2 ** n)
            tested += 1; bad += model != sum(Wparts(tuple(A), M, tri))
    print("s=%d: %d triples, model != direct on %d" % (n + 3, tested, bad))
