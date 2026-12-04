"""Round 11 checks (corrected: + 2Q, Q = #{q_uv in L}, q_uv = -3 at u, +2 at v, +1 at w, 0 at d) for s = 4 (one outer element d), over all valid 4-sets containing 0, odd M <= 101.
Reviewer 11a: 2W = 10 Z + 2 P + R with
  z_uv: -2 at u, +2 at v, -1 at w, +1 at d    p_uv: -3 at u, +2 at v, 0 at w, +1 at d    r_uv: -4 at u, +2 at v, +1 at w, +1 at d
(Z, P, R = how many of these 6 vectors each lie in L), and Z <= 2, P <= 2, P + R <= 3, max W = 21/2,
and W_a = 5 forces W_b = W_c = 5/2."""
from itertools import combinations, permutations, combinations_with_replacement as cr
from fractions import Fraction as Fr
def valid(A, M):
    t = sum(A) % M; return all(sum(T) % M != t or sorted(T) == sorted(A) for T in cr(A, len(A)))
def ss(D, M):
    r = {0}
    for d in D: r = r | {(v + d) % M for v in r}
    return r
def Wparts(A, M, tri):  # direct from definitions: W_a = 4 C_xy/(N/4) + 2 f_x + 2 f_y
    out = []
    for an in tri:
        o = [v for v in tri if v != an]
        D = [(v - an) % M for v in A if v != an]; N = 2 ** len(D); S = ss(D, M)
        H = {x: {(v - x) % M for v in ss([e for e in D if e != x], M)} for x in D}
        x, y = (o[0] - an) % M, (o[1] - an) % M
        f = lambda z: Fr(len(H[z] & S), N // 2)
        out.append(4 * Fr(len(H[x] & H[y]), N // 4) + 2 * f(x) + 2 * f(y))
    return out
stats = dict(Qmax=0, Qpos=0, maxWQ=Fr(0), sets=0, triples=0, idfail=0, Z3=0, P3=0, PR4=0, maxW=Fr(0), wa5=0, wa5bad=0)
eq_example = None
for M in range(15, 102, 2):
    for rest in combinations(range(1, M), 3):
        A = (0,) + rest
        if not valid(A, M): continue
        stats['sets'] += 1
        for tri in combinations(A, 3):
            d = [v for v in A if v not in tri][0]
            inL = lambda coef: sum(c * v for c, v in zip(coef, tri + (d,))) % M == 0
            Z = P = R = Q = 0; Pfrom = {}; PRfrom = {}
            for ui, vi in permutations(range(3), 2):
                wi = 3 - ui - vi
                def vec(cu, cv, cw):
                    z = [0, 0, 0, 1]; z[ui] = cu; z[vi] = cv; z[wi] = cw; return z
                Z += inL(vec(-2, 2, -1)); P += inL(vec(-3, 2, 0)); R += inL(vec(-4, 2, 1))
                q = [0, 0, 0, 0]; q[ui] = -3; q[vi] = 2; q[wi] = 1; Q += inL(q)
            parts = Wparts(A, M, tri); W = sum(parts)
            stats['triples'] += 1
            if 2 * W != 10 * Z + 2 * P + R + 2 * Q: stats['idfail'] += 1
            stats['Qmax'] = max(stats['Qmax'], Q); stats['Qpos'] += Q > 0
            if Q and W > stats['maxWQ']: stats['maxWQ'] = W
            stats['Z3'] += Z > 2; stats['P3'] += P > 2; stats['PR4'] += P + R > 3
            if W > stats['maxW']: stats['maxW'] = W; eq_example = (M, A, tri, [str(p) for p in parts])
            if max(parts) == 5:
                stats['wa5'] += 1
                if sorted(parts) != [Fr(5, 2), Fr(5, 2), 5]: stats['wa5bad'] += 1
print({k: (str(v) if isinstance(v, Fr) else v) for k, v in stats.items()})
print("an extremal triple:", eq_example)
M = 15; A = (0, 3, 4, 13); print("reviewer example {0,3,4,13} mod 15 valid:", valid(A, M), [(t, str(sum(Wparts(A, M, t)))) for t in combinations(A, 3)])
