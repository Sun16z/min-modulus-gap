"""Anatomy of the Cauchy-Schwarz bound for U_b.
Edges (S, x) with x not in S, S ⊆ D = D_b; endpoint Sigma(S) - x.
 fallback: endpoint in Sigma(D); otherwise it lands in Y.
Collisions in Y: two edges (S1,x1) != (S2,x2) with the same endpoint.  Then x2 ∈ S1 or x1 ∈ S2.
 type 'both' : x2 ∈ S1 and x1 ∈ S2  (a coincidence 2x2 + P = 2x1 + Q, both sides doubled)
 type 'one'  : exactly one of them."""
import subprocess, collections, itertools, sys
def sets(s, M):
    out = subprocess.run(["./twogp", str(s), str(M)], capture_output=True, text=True).stdout
    return {tuple(sorted(int(v) for v in l.split(":")[1].split())) for l in out.splitlines() if l.startswith("VALID")}
def anatomy(A, M, b):
    D = [(a - b) % M for a in A if a != b]; m = len(D)
    sums = {}
    for mask in range(1 << m):
        sums[mask] = sum(D[i] for i in range(m) if mask >> i & 1) % M
    sig = set(sums.values())
    hits = collections.defaultdict(list); F = 0
    for mask, v in sums.items():
        for i in range(m):
            if mask >> i & 1: continue
            w = (v - D[i]) % M
            if w in sig: F += 1
            else: hits[w].append((mask, i))
    E = sum(len(h) for h in hits.values()); Q = sum(len(h) ** 2 for h in hits.values())
    both = one = 0
    for h in hits.values():
        for (m1, i1), (m2, i2) in itertools.combinations(h, 2):
            a, c = (m1 >> i2) & 1, (m2 >> i1) & 1
            if a and c: both += 1
            elif a or c: one += 1
            else: raise SystemExit("tournament property violated")
    return dict(m=m, F=F / (m * 2 ** (m - 1)), Y=len(hits), E=E, Q=Q, cs=E * E / Q,
                both=both, one=one, maxdeg=max(len(h) for h in hits.values()))
for s, Ms in [(5, [31, 35, 41]), (6, [63, 75, 81]), (7, [127, 155, 163]), (8, [255, 315])]:
    for M in Ms:
        rows = []
        for A in sets(s, M):
            for b in A: rows.append(anatomy(A, M, b))
        r = min(rows, key=lambda r: r["cs"])
        h = 2 ** (s - 1)
        print(f"s={s} M={M}: worst anchor  fallback={r['F']:.3f}  E/(m2^(m-1))={r['E']/(r['m']*h/2):.3f}  "
              f"sum deg^2/E={r['Q']/r['E']:.2f}  maxdeg={r['maxdeg']}  collisions both={r['both']} one={r['one']}  "
              f"CS ratio={(h + r['cs'])/h:.3f} true={(h + r['Y'])/h:.3f}")
