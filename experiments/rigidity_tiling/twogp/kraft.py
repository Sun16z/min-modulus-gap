"""Fallback of direction x as a Kraft-type sum.  T ⊆ D\\x falls back iff Σ(T) + 2x = Σ(S) with
S ⊆ D\\x, |S| ≤ |T|.  Cancelling C = S ∩ T leaves a reduced relation (T0, S0), disjoint, with
Σ(T0) + 2x = Σ(S0).  Each reduced relation r covers the 2^(m-1-w) sets T = T0 ∪ C with C disjoint
from T0 ∪ S0 (w = |T0| + |S0|), so f_x ≤ K_x := Σ_r 2^(-w(r)), with equality if the covered
families are disjoint.  w = 1 only for T0 = {y}, S0 = ∅, i.e. y + 2x = 0 (a doubling triple
through the anchor), contributing exactly 1/2."""
import subprocess, collections
def sets(s, M):
    out = subprocess.run(["./twogp", str(s), str(M)], capture_output=True, text=True).stdout
    return {tuple(sorted(int(v) for v in l.split(":")[1].split())) for l in out.splitlines() if l.startswith("VALID")}
worst = collections.defaultdict(lambda: (0, 0, None))
for s, Ms in [(5, [31, 35, 37, 39, 41, 43]), (6, [63, 64, 75, 77, 79, 81, 95]), (7, [127, 155, 157, 159, 163])]:
    for M in Ms:
        for A in sets(s, M):
            if any((a - c) % M == M // 2 and M % 2 == 0 for a in A for c in A): continue  # half-turn pair
            for b in A:
                D = [(a - b) % M for a in A if a != b]; m = len(D)
                sm = {mask: sum(D[i] for i in range(m) if mask >> i & 1) % M for mask in range(1 << m)}
                inv = {v: k for k, v in sm.items()}
                for i in range(m):
                    full = ((1 << m) - 1) & ~(1 << i)
                    fb = 0; red = set()
                    for T in range(1 << m):
                        if T >> i & 1: continue
                        S = inv.get((sm[T] + 2 * D[i]) % M)
                        if S is None or S >> i & 1: continue
                        if bin(S).count("1") > bin(T).count("1"): continue
                        fb += 1; C = S & T; red.add((T & ~C, S & ~C))
                    f = fb / 2 ** (m - 1)
                    K = sum(2.0 ** -(bin(t).count("1") + bin(u).count("1")) for t, u in red)
                    ws = sorted(bin(t).count("1") + bin(u).count("1") for t, u in red)
                    if f > worst[s][0]: worst[s] = (f, K, ws)
for s, (f, K, ws) in sorted(worst.items()):
    print(f"s={s}: max fallback f_x = {f:.4f}, its Kraft sum K_x = {K:.4f}, relation lengths {ws}")
