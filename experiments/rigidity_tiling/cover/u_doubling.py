# Induction test: for valid A, anchor b, x ∈ A\{b}: δ(x) = |U_b(A)| − 2|U_b(A \ {x})|.
# Need δ(x) >= 1 for some x (or all x) to make |U_b| >= 2^s − 1 inductive.
import sys, subprocess
def U(A, b, M):
    D = [(a - b) % M for a in A if a != b]
    Sb = {0}
    for d in D: Sb |= {(t + d) % M for t in Sb}
    out = set(Sb)
    for x in D: out |= {(t - x) % M for t in Sb}
    return len(out)
s = int(sys.argv[1])
for M in map(int, sys.argv[2:]):
    out = subprocess.run(["./casea_all", str(s), str(M), "0" if M % 2 else "1"], capture_output=True, text=True).stdout
    sets = [list(map(int, l.split()[1:])) for l in out.splitlines() if l.startswith("SET")]
    if not sets: continue
    worst_best, worst_all = None, None; fails_some = 0; total = 0
    for A in sets:
        for b in A:
            uA = U(A, b, M)
            ds = [uA - 2 * U([a for a in A if a != x], b, M) for x in A if x != b]
            total += 1
            best, worst = max(ds), min(ds)
            worst_best = best if worst_best is None else min(worst_best, best)
            worst_all = worst if worst_all is None else min(worst_all, worst)
            fails_some += worst < 1
    print(f"s={s} M={M}: (set,anchor) pairs {total}; min over pairs of max_x δ = {worst_best}; "
          f"min over all δ = {worst_all}; pairs with some x having δ<1: {fails_some}", flush=True)
