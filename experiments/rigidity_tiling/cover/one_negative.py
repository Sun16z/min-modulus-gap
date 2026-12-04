# U_b = Σ_b ∪ ⋃_{x ∈ D_b} (Σ_b − x): subset sums of D_b = (A − b)\{0} with at most one element subtracted.
# Question: is min_b |U_b| >= 2^s − 1 for every valid s-set (odd M), or even max_b?
import sys, subprocess
def subsums(D, M):
    out = {0}
    for d in D: out |= {(t + d) % M for t in out}
    return out
s = int(sys.argv[1])
for M in map(int, sys.argv[2:]):
    out = subprocess.run(["./casea_all", str(s), str(M), "0" if M % 2 else "1"], capture_output=True, text=True).stdout
    sets = [list(map(int, l.split()[1:])) for l in out.splitlines() if l.startswith("SET")]
    if not sets: print(f"s={s} M={M}: no valid sets"); continue
    mins, maxs = [], []
    for A in sets:
        sizes = []
        for b in A:
            D = [(a - b) % M for a in A if a != b]
            Sb = subsums(D, M); U = set(Sb)
            for x in D: U |= {(t - x) % M for t in Sb}
            sizes.append(len(U))
        mins.append(min(sizes)); maxs.append(max(sizes))
    print(f"s={s} M={M} ({len(sets)} classes): target 2^s-1={2**s-1}; min_b|U_b| ranges {min(mins)}..{max(mins)}, max_b|U_b| ranges {min(maxs)}..{max(maxs)}", flush=True)
