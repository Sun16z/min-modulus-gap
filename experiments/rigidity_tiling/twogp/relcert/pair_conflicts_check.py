"""Independent check (no HNF, no reviewer oracle) of every pair the certificates treat as incompatible:
z_i, z_j cannot both lie in L of a valid set in an odd group iff some nonzero Δ vector lies in
span_{Z[1/2]}(z_i, z_j) ∩ Z^s (the 2-saturation of their span).  Tested by Cramer's rule on a nonzero 2x2 minor:
δ = α z_i + β z_j with α, β rationals whose denominators are powers of 2."""
import sys
from itertools import combinations, product
sys.path.insert(0, '.')
from solve_w import candidates, delta, quick_conflict
from exactgraph import make_graph
from solve_w import Solver
def twopow(x):
    while x % 2 == 0: x //= 2
    return x in (1, -1)
def in_span2(zi, zj, d):
    s = len(zi)
    for p, q in combinations(range(s), 2):
        det = zi[p] * zj[q] - zi[q] * zj[p]
        if det: break
    else:   # parallel: zj = c zi or zero
        g = zi if any(zi) else zj
        k = next(t for t in range(s) if g[t]); 
        if d[k] * 1 == 0 and any(d): return False
        from fractions import Fraction as F
        c = F(d[k], g[k]); return all(F(d[t]) == c * g[t] for t in range(s)) and twopow(c.denominator) 
    from fractions import Fraction as F
    a = F(d[p] * zj[q] - d[q] * zj[p], det); b = F(zi[p] * d[q] - zi[q] * d[p], det)
    return all(a * zi[t] + b * zj[t] == d[t] for t in range(s)) and twopow(a.denominator) and twopow(b.denominator)
for n in (1, 2, 3):
    S = Solver(n); Z = S.Z; adj = make_graph(S); D = [tuple(int(x) for x in v) + (-int(sum(v)),) for v in delta(n + 3)]; assert len(D[0]) == len(Z[0])
    full = lambda z: tuple(z) if len(z) == n + 3 else tuple(z)
    incompatible = [(i, j) for i in range(len(Z)) for j in range(i) if not (adj[i] >> j & 1)]
    bad = 0
    for i, j in incompatible:
        if not any(in_span2(Z[i], Z[j], d) for d in D): bad += 1
    # also: every single candidate must itself be compatible (no forbidden vector in its own 2-saturation)
    single_bad = sum(any(in_span2(z, z, d) for d in D) for z in Z)
    print("n=%d candidates=%d incompatible pairs=%d unconfirmed=%d singles with a forbidden multiple=%d" % (n, len(Z), len(incompatible), bad, single_bad), flush=True)
