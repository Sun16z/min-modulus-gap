# Size-3 coincidences P ~ Q (disjoint size-3 multisets of elements of A, equal sums mod M).
# Validity forbids them when P or Q has 3 distinct elements, so both sides must have a repeat:
#   "doubling":   {a,a,d} ~ {b,b,b}   (d + 2a = 3b, i.e. a, b, d is a doubling triple)
#   "two-pairs":  {a,a,b} ~ {c,c,d}   (2a + b = 2c + d, four distinct elements)
#   "triples":    {a,a,a} ~ {b,b,b}   (3a = 3b, needs 3 | M)
import sys, subprocess, collections, itertools
def classify(A, M):
    ms = [m for m in itertools.combinations_with_replacement(sorted(A), 3) if len(set(m)) < 3]
    by = collections.defaultdict(list)
    for m in ms: by[sum(m) % M].append(m)
    cnt = collections.Counter()
    for L in by.values():
        for P, Q in itertools.combinations(L, 2):
            if set(P) & set(Q): continue
            kinds = sorted([len(set(P)), len(set(Q))])
            cnt[{(1, 2): "doubling", (2, 2): "two-pairs", (1, 1): "triples"}[tuple(kinds)]] += 1
    return cnt
s = int(sys.argv[1])
for M in map(int, sys.argv[2:]):
    out = subprocess.run(["./casea_all", str(s), str(M), "0" if M % 2 else "1"], capture_output=True, text=True).stdout
    sets = [list(map(int, l.split()[1:])) for l in out.splitlines() if l.startswith("SET")]
    tot = collections.Counter(); 
    for A in sets: tot += classify(A, M)
    print(f"s={s} M={M}: {len(sets)} classes, size-3 coincidences {dict(tot)}", flush=True)
