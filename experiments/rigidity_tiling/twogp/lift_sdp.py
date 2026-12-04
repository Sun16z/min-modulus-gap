"""Round 10: add Bochner positivity to lift_lp.py.  Rt is positive definite on Z^3 (Gram matrix of the translates of
the lifted subset-sum set), so for a window V = {-r..r}^3 the matrix [Rt(u - v)] is PSD with unit diagonal (Q = 1)."""
import sys, itertools, numpy as np, cvxpy as cp
def solve(k, r):
    K = max(k + 3, 2 * r)
    def free(v): return abs(sum(v)) <= k and v != (0, 0, 0) and max(v) >= 2 and min(v) <= -2
    pts = [v for v in itertools.product(range(-K, K + 1), repeat=3) if free(v)]
    rep = {}; var = []
    for v in pts:
        w = tuple(-x for x in v)
        if w in rep: rep[v] = rep[w]
        else: rep[v] = len(var); var.append(v)
    x = cp.Variable(len(var), nonneg=True)
    def val(v):
        if v == (0, 0, 0): return 1.0
        return x[rep[v]] if v in rep else 0.0
    cons = [x <= 1]
    for an in range(3):
        oi = [i for i in range(3) if i != an]; L = {}
        for v in pts: L.setdefault((v[oi[0]], v[oi[1]]), []).append(rep[v])
        for key, ids in L.items(): cons.append(cp.sum(x[ids]) <= 1)
        for (p, q) in list(L):
            ids = [i for dp in (0, 1) for dq in (0, 1) for i in L.get((p + dp, q + dq), [])]
            cons.append(cp.sum(x[ids]) <= 1)
    obj = 0
    W = [((2, -1), 5), ((-1, 2), 5), ((2, -2), 4), ((2, 0), 2), ((0, 2), 2), ((2, 1), 1), ((1, 2), 1)]
    for an in range(3):
        oi = [i for i in range(3) if i != an]
        for (p, q), w in W:
            ids = [rep[v] for v in pts if v[oi[0]] == p and v[oi[1]] == q]
            if ids: obj = obj + w * cp.sum(x[ids])
    if r > 0:
        Vw = list(itertools.product(range(-r, r + 1), repeat=3)); n = len(Vw)
        G = cp.Variable((n, n), symmetric=True)
        for i in range(n):
            for j in range(i, n):
                d = tuple(Vw[i][t] - Vw[j][t] for t in range(3)); cons.append(G[i, j] == val(d))
        cons.append(G >> 0)
    prob = cp.Problem(cp.Maximize(obj), cons); prob.solve(solver="CLARABEL")
    return prob.value
for k in [int(a) for a in sys.argv[2:]]:
    print("k=%d (s=%d) window r=%s: max W = %.4f" % (k, k + 3, sys.argv[1], solve(k, int(sys.argv[1])))); sys.stdout.flush()
