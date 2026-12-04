"""Check: U_b = Σ(D) ∪ ⋃_x (Σ(D) − x) is the reflection of Σ(D) + ({0} ∪ D), because
Σ(D) = ΣD − Σ(D).  So |U_b| = |Σ(D) + D₀| with D₀ = D ∪ {0}, and
Σ(D) + D₀ = Σ(D) ∪ ⋃_x (Σ(D \\ x) + 2x)."""
import subprocess
def sets(s, M):
    out = subprocess.run(["./twogp", str(s), str(M)], capture_output=True, text=True).stdout
    return {tuple(sorted(int(v) for v in l.split(":")[1].split())) for l in out.splitlines() if l.startswith("VALID")}
ok = 0
for s, M in [(5, 31), (5, 35), (6, 63), (6, 75), (7, 127), (7, 155), (7, 159)]:
    for A in sets(s, M):
        for b in A:
            D = [(a - b) % M for a in A if a != b]
            sig = {0}
            for d in D: sig |= {(v + d) % M for v in sig}
            U = set(sig) | {(v - d) % M for v in sig for d in D}
            V = {(v + d) % M for v in sig for d in D + [0]}
            W = set(sig)
            for i, x in enumerate(D):
                rest = {0}
                for j, d in enumerate(D):
                    if j != i: rest |= {(v + d) % M for v in rest}
                W |= {(v + 2 * x) % M for v in rest}
            assert len(U) == len(V) == len(W), (A, b)
            ok += 1
print("identity |U_b| = |Σ(D) + D0| = |Σ ∪ ⋃(Σ(D\\x) + 2x)| holds on", ok, "set/anchor pairs")
