# Gemini direction 1 check. For valid A, anchor b, D_b = (A - b) \ {0} (size s-1),
# Sigma_b = subset sums of D_b (exactly 2^(s-1) distinct, by validity).
# For x in D_b: E_b(x) = #{S ⊆ D_b \ {x} : Σ(S) - x ∈ Sigma_b}, ratio r = E / 2^(s-2).
# Claim to test: r >= 1/2 iff some y in D_b \ {x} has 2x + y = 0 (a doubling triple), else r <= 1/4.
import sys, subprocess, itertools, collections
def subsums(D, M):
    out = {0}
    for d in D: out |= {(t + d) % M for t in out}
    return out
s = int(sys.argv[1])
for M in map(int, sys.argv[2:]):
    out = subprocess.run(["./casea_all", str(s), str(M), "0" if M % 2 else "1"], capture_output=True, text=True).stdout
    sets = [list(map(int, l.split()[1:])) for l in out.splitlines() if l.startswith("SET")]
    with_t, without_t = [], []; union_ratio = []
    for A in sets:
        for b in A:
            D = [(a - b) % M for a in A if a != b]
            Sb = subsums(D, M); assert len(Sb) == 2 ** (s - 1)
            U = set(Sb)
            for x in D:
                rest = [d for d in D if d != x]
                E = 0
                for k in range(len(rest) + 1):
                    for S in itertools.combinations(rest, k):
                        if (sum(S) - x) % M in Sb: E += 1
                r = E / 2 ** (s - 2)
                (with_t if any((2 * x + y) % M == 0 for y in rest) else without_t).append(r)
                U |= {(t - x) % M for t in Sb}
            union_ratio.append(len(U) / M)
    f = lambda L: f"n={len(L)} min={min(L):.3f} max={max(L):.3f}" if L else "none"
    print(f"s={s} M={M} ({len(sets)} classes): with triple {f(with_t)} | without {f(without_t)} | "
          f"|Σ_b ∪ ⋃(Σ_b - x)|/M in [{min(union_ratio):.3f}, {max(union_ratio):.3f}]", flush=True)
