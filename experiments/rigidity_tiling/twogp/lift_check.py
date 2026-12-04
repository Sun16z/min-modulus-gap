"""Round 10: lift of the three anchor autocorrelations to one function on Z^3.
Rt(al,be,ga) = #{(T1,T2) subsets of S = A\\{a,b,c}: Σ T1 - Σ T2 = al a + be b + ga c (mod M), |T1|-|T2| = al+be+ga}.
Checks: (1) R_a(be x + ga y) = Σ_al Rt(al,be,ga) with x=b-a, y=c-a (and cyclically for anchors b, c);
(2) Rt(v) = 0 whenever v != 0 and (max v <= 1 or min v >= -1)   [the relation would lie in Δ or -Δ];
(3) how far out along the free coordinate the objective mass of W sits (distance profile)."""
import sys, random
from itertools import combinations, combinations_with_replacement as cr
from collections import Counter
def valid(A, M):
    t = sum(A) % M; return all(sum(T) % M != t or sorted(T) == sorted(A) for T in cr(A, len(A)))
def lifted(S, M):
    pts = Counter()
    for r in range(len(S) + 1):
        for T in combinations(S, r): pts[(sum(T) % M, r)] += 1
    return pts
def analyse(A, M, tri, verbose=False):
    a, b, c = tri; S = [v for v in A if v not in tri]; k = len(S); Q = 2 ** k
    P = lifted(S, M); keys = list(P)
    diff = Counter()
    for (g1, d1) in keys:
        for (g2, d2) in keys: diff[((g1 - g2) % M, d1 - d2)] += 1
    # find (al,be,ga) for each difference: search al,be,ga in a box with al+be+ga = d
    K = k + 3; Rt = Counter()
    for al in range(-K, K + 1):
        for be in range(-K, K + 1):
            for ga in range(-K, K + 1):
                d = al + be + ga
                if abs(d) > k: continue
                v = diff.get(((al * a + be * b + ga * c) % M, d), 0)
                if v: Rt[(al, be, ga)] = v
    ok_zero = all(v == (0, 0, 0) or not (max(v) <= 1 or min(v) >= -1) for v in Rt)
    def R(anchor, others, t):  # direct autocorrelation from the anchor
        D = [(v - anchor) % M for v in S]; B = set()
        for r in range(k + 1):
            for T in combinations(D, r): B.add(sum(T) % M)
        return len(B & {(e + t) % M for e in B})
    ok_line = True; W = 0; prof = Counter()
    lines = [((2, -1), 5), ((-1, 2), 5), ((2, -2), 4), ((2, 0), 2), ((0, 2), 2), ((2, 1), 1), ((1, 2), 1)]
    for idx, (anc, o1, o2) in enumerate([(a, b, c), (b, a, c), (c, a, b)]):
        x, y = (o1 - anc) % M, (o2 - anc) % M
        for (p, q), w in lines:
            direct = R(anc, (o1, o2), p * x + q * y)
            pos = [None] * 3
            s_ = 0
            for v, cnt in Rt.items():
                coords = {0: v[0], 1: v[1], 2: v[2]}
                # anchor index in (a,b,c) order and the two other coordinate slots
                ai = [0, 1, 2][idx]; oi = [i for i in range(3) if i != ai]
                if (coords[oi[0]], coords[oi[1]]) == (p, q):
                    s_ += cnt; prof[abs(coords[ai] + (p + q))] += w * cnt   # distance of the anchor coefficient from -(p+q)
            if s_ != direct: ok_line = False
            W += w * direct
    return ok_zero, ok_line, W / Q, prof, Q
random.seed(3)
cases = [((1, 2, 4, 8, 16, 32), 63, None), ((0, 1, 3, 44, 62, 75), 83, None)]
while len(cases) < 6:
    M = random.choice([81, 89, 93]); A = tuple(sorted([0] + random.sample(range(1, M), 5)))
    if valid(A, M): cases.append((A, M, None))
for A, M, _ in cases:
    worst = None
    for tri in combinations(A, 3):
        oz, ol, W, prof, Q = analyse(A, M, tri)
        if not (oz and ol): print("FAIL", A, M, tri, oz, ol); break
        if worst is None or W > worst[0]: worst = (W, tri, prof)
    print(A, M, "all triples ok; max W %.4f at %s; objective mass by free-coordinate offset %s" % (worst[0], worst[1], dict(sorted(worst[2].items()))))
