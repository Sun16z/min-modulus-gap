"""Outside suggestion: bound |Y|, Y = U_b \\ Sigma_b, by Cauchy-Schwarz on the bipartite graph
(S, x) -> Sigma(S) - x.  Reports the ratio (2^(s-1) + E^2/sum deg^2) / 2^(s-1) and the true
|U_b| / 2^(s-1), minimised over anchors, for the valid two-progression sets found by twogp."""
import subprocess, collections
def sets(s, M):
    out = subprocess.run(["./twogp", str(s), str(M)], capture_output=True, text=True).stdout
    res = set()
    for line in out.splitlines():
        if line.startswith("VALID"):
            res.add(tuple(sorted(int(v) for v in line.split(":")[1].split())))
    return res
def stats(A, M):
    s = len(A); best = None
    for b in A:
        D = [(a - b) % M for a in A if a != b]
        sig = [0]
        for d in D: sig = sig + [(x + d) % M for x in sig]
        S = set(sig)
        deg = collections.Counter()
        for v in sig:
            for d in D:
                w = (v - d) % M
                if w not in S: deg[w] += 1
        E = sum(deg.values()); Q = sum(c * c for c in deg.values())
        cs = E * E / Q if Q else 0
        h = 2 ** (s - 1)
        row = ((h + cs) / h, (h + len(deg)) / h)
        if best is None or row[1] < best[1]: best = row
    return best
for s, Ms in [(5, [31, 35, 37, 39, 41]), (6, [63, 75, 77, 79, 81]), (7, [127, 155, 157, 159, 161, 163])]:
    for M in Ms:
        ss = sets(s, M)
        if not ss: continue
        rows = [stats(A, M) for A in ss]
        print(f"s={s} M={M} sets={len(ss)}: CS ratio min {min(r[0] for r in rows):.3f}  "
              f"true |U_b|/2^(s-1) min {min(r[1] for r in rows):.3f}")
