# For valid A, anchor b, D = (A-b)\{0}, every split D = D1 ⊔ D2 (D1 nonempty):
# is U(D1) + Σ(D2) collision-free, i.e. |U(D1) + Σ(D2)| = |U(D1)| * |Σ(D2)| ?
import sys, subprocess, itertools
def S(D, M):
    out = {0}
    for d in D: out |= {(t + d) % M for t in out}
    return out
def U(D, M):
    s = S(D, M); out = set(s)
    for x in D: out |= {(t - x) % M for t in s}
    return out
s = int(sys.argv[1])
for M in map(int, sys.argv[2:]):
    out = subprocess.run(["./casea_all", str(s), str(M), "0" if M % 2 else "1"], capture_output=True, text=True).stdout
    sets = [list(map(int, l.split()[1:])) for l in out.splitlines() if l.startswith("SET")]
    tot = free = 0; worst = 1.0
    for A in sets[:300]:
        for b in A:
            D = [(a - b) % M for a in A if a != b]
            for k in range(1, len(D)):
                for D1 in itertools.combinations(D, k):
                    D2 = [d for d in D if d not in D1]
                    u1, s2 = U(list(D1), M), S(D2, M)
                    size = len({(x + y) % M for x in u1 for y in s2})
                    tot += 1; free += size == len(u1) * len(s2)
                    worst = min(worst, size / (len(u1) * len(s2)))
    print(f"s={s} M={M}: splits {tot}, collision-free {free}, worst ratio {worst:.3f}", flush=True)
