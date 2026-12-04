"""Structure of a point y of Y hit by many directions: sizes |S_i| and the relation pattern.
'one' pair i -> j (x_j in S_i, x_i not in S_j) forces |S_i| >= |S_j| + 2 (validity);
'both' pairs (x_j in S_i and x_i in S_j) have no size constraint from a single coincidence."""
import collections, itertools, sys
def hits(A, M, b):
    D = [(a - b) % M for a in A if a != b]; m = len(D)
    sums = {mask: sum(D[i] for i in range(m) if mask >> i & 1) % M for mask in range(1 << m)}
    sig = set(sums.values()); h = collections.defaultdict(list)
    for mask, v in sums.items():
        for i in range(m):
            if not mask >> i & 1:
                w = (v - D[i]) % M
                if w not in sig: h[w].append((mask, i))
    return m, h
viol = 0; cliq = collections.Counter(); sizegap = collections.Counter()
for s, M, A in [(8, 255, [1, 2, 4, 8, 16, 32, 64, 128]), (7, 127, [1, 2, 4, 8, 16, 32, 64]),
                (9, 511, [1 << i for i in range(9)])]:
    for b in A:
        m, h = hits(A, M, b)
        for y, e in h.items():
            d = len(e)
            # largest clique of 'both' pairs
            best = 1
            for r in range(2, d + 1):
                for sub in itertools.combinations(e, r):
                    if all((m1 >> i2 & 1) and (m2 >> i1 & 1) for (m1, i1), (m2, i2) in itertools.combinations(sub, 2)):
                        best = r
            cliq[(s, d, best)] += 1
            for (m1, i1), (m2, i2) in itertools.combinations(e, 2):
                a, c = m1 >> i2 & 1, m2 >> i1 & 1
                if a != c:
                    big, small = (m1, m2) if a else (m2, m1)
                    g = bin(big).count("1") - bin(small).count("1")
                    sizegap[g] += 1
                    if g < 2: viol += 1
print("one-pairs size gap |S_i|-|S_j| histogram:", dict(sorted(sizegap.items())), " violations of >=2:", viol)
for s in (7, 8, 9):
    print(f"s={s}: (in-degree, largest 'both' clique) -> count:",
          {k[1:]: v for k, v in sorted(cliq.items()) if k[0] == s})
