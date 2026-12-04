"""Survey over many valid sets: max in-degree of a point of Y = U_b \\ Sigma_b, and the fallback
fraction f, over every anchor.  Sets: all valid two-progression sets for s = 5..8 at several M,
plus random valid sets at larger M."""
import random, subprocess, collections, sys
from collisions import anatomy
def twogp_sets(s, M):
    out = subprocess.run(["./twogp", str(s), str(M)], capture_output=True, text=True).stdout
    return {tuple(sorted(int(v) for v in l.split(":")[1].split())) for l in out.splitlines() if l.startswith("VALID")}
def valid(A, M):
    s = len(A); t = sum(A) % M
    dp = [[0] * M for _ in range(s + 1)]; dp[0][0] = 1
    for x in A:
        for k in range(1, s + 1):
            p, c = dp[k - 1], dp[k]
            for r in range(M):
                v = c[r] + p[r - x]
                c[r] = 2 if v > 2 else v
    return dp[s][t] == 1
random.seed(1)
stats = collections.defaultdict(lambda: [0, 0.0, 0.0])  # s -> maxdeg, max f, max Q/E
def feed(s, A, M):
    for b in A:
        r = anatomy(A, M, b)
        st = stats[s]
        st[0] = max(st[0], r["maxdeg"]); st[1] = max(st[1], r["F"]); st[2] = max(st[2], r["Q"] / r["E"])
for s in range(5, 9):
    for M in range(2 ** s - 1, int(1.4 * 2 ** s), 2 if s >= 7 else 1):
        for A in twogp_sets(s, M): feed(s, A, M)
    print(f"s={s} two-progression sets: maxdeg={stats[s][0]} (m={s-1})  max fallback={stats[s][1]:.3f}  max Q/E={stats[s][2]:.2f}", flush=True)
for s in (5, 6, 7):
    found = 0
    while found < 150:
        M = random.randint(2 ** s, 3 * 2 ** s)
        A = sorted(random.sample(range(M), s))
        if valid(A, M):
            found += 1; feed(s, A, M)
    print(f"s={s} + random valid sets: maxdeg={stats[s][0]}  max fallback={stats[s][1]:.3f}  max Q/E={stats[s][2]:.2f}", flush=True)
