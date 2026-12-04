"""Round 10 test: how strong is a *local* relaxation of W on the lifted function Rt : Z^3 -> [0, Q] (Q = 1)?
Constraints, all proved: Rt >= 0, Rt(v) = Rt(-v), Rt(v) = 0 if v != 0 and (max v <= 1 or min v >= -1),
Rt(v) = 0 if |al+be+ga| > k (k = s - 3 outer elements), each anchor's line sums <= 1,
and for each anchor every 2x2 block of lines (pairwise king-move differences, whose autocorrelation vanishes) sums to <= 1.
Objective: W = Σ_anchors [5L(2,-1) + 5L(-1,2) + 4L(2,-2) + 2L(2,0) + 2L(0,2) + L(2,1) + L(1,2)]."""
import sys, numpy as np
from scipy.optimize import linprog
from scipy.sparse import lil_matrix
def solve(k, K=None):
    K = K if K is not None else k + 3
    pts = [(a, b, c) for a in range(-K, K + 1) for b in range(-K, K + 1) for c in range(-K, K + 1)
           if abs(a + b + c) <= k and (a, b, c) != (0, 0, 0) and max(a, b, c) >= 2 and min(a, b, c) <= -2]
    # symmetry: one variable per pair {v, -v}
    rep = {}; var = []
    for v in pts:
        w = tuple(-x for x in v)
        if w in rep: rep[v] = rep[w]
        else: rep[v] = len(var); var.append(v)
    n = len(var)
    def line(anchor, p, q):  # points with the two non-anchor coordinates equal to (p, q)
        oi = [i for i in range(3) if i != anchor]
        return [v for v in pts if v[oi[0]] == p and v[oi[1]] == q]
    obj = np.zeros(n)
    W = [((2, -1), 5), ((-1, 2), 5), ((2, -2), 4), ((2, 0), 2), ((0, 2), 2), ((2, 1), 1), ((1, 2), 1)]
    for an in range(3):
        for (p, q), w in W:
            for v in line(an, p, q): obj[rep[v]] += w
    rows = []
    rng = range(-2 * K, 2 * K + 1)
    for an in range(3):
        oi = [i for i in range(3) if i != an]
        L = {}
        for v in pts: L.setdefault((v[oi[0]], v[oi[1]]), []).append(v)
        for key, vs in L.items(): rows.append(vs)                                    # line sum <= 1
        for (p, q) in list(L):
            blk = [L.get((p + dp, q + dq), []) for dp in (0, 1) for dq in (0, 1)]
            vs = [v for b in blk for v in b]
            if sum(1 for b in blk if b) >= 2: rows.append(vs)                        # 2x2 block <= 1
    Aub = lil_matrix((len(rows), n))
    for i, vs in enumerate(rows):
        for v in vs: Aub[i, rep[v]] += 1
    res = linprog(-obj, A_ub=Aub.tocsr(), b_ub=np.ones(len(rows)), bounds=(0, 1), method="highs")
    return -res.fun, n, len(rows)
for k in [int(x) for x in sys.argv[1:]] or [1, 2, 3, 4, 6, 8, 12]:
    val, n, r = solve(k)
    print("outer elements k=%d (s=%d): LP max W = %.4f   [%d variables, %d constraints]" % (k, k + 3, val, n, r)); sys.stdout.flush()
