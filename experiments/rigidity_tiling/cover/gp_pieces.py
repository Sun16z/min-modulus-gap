# For each canonical valid s-set A mod M (read from casea_all output), compute the least number of
# pieces in a partition of A into "doubling progressions" c + u*{1, 2, 4, ..., 2^(L-1)} (L >= 1),
# i.e. chains of the affine doubling map x -> 2x - c. Mersenne set: 1 piece; two-chain set: 2.
import sys, subprocess, collections, functools
def pieces(A, M):
    A = sorted(A); idx = {a: i for i, a in enumerate(A)}; s = len(A)
    cand = set()
    for c in range(M):
        for a in A:
            mask = 0; x = a
            while x in idx and not (mask >> idx[x]) & 1:
                mask |= 1 << idx[x]; cand.add(mask); x = (2 * x - c) % M
    cand = sorted(cand)
    full = (1 << s) - 1
    @functools.lru_cache(None)
    def best(rem):
        if rem == 0: return 0
        low = rem & -rem
        return 1 + min(best(rem & ~m) for m in cand if m & low and m & rem == m)
    return best(full)
s = int(sys.argv[1])
for M in map(int, sys.argv[2:]):
    out = subprocess.run(["./casea_all", str(s), str(M), "0" if M % 2 else "1"], capture_output=True, text=True).stdout
    sets = [list(map(int, l.split()[1:])) for l in out.splitlines() if l.startswith("SET")]
    hist = collections.Counter(pieces(A, M) for A in sets)
    print(f"s={s} M={M}: {len(sets)} classes, pieces histogram {dict(sorted(hist.items()))}", flush=True)
