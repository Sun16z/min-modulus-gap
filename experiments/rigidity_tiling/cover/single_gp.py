# Lemma check: B = {1, 2, ..., 2^(s-1)} is NOT valid mod M = 2^s + d for 1 <= d < 2^(s-3),
# via the explicit witness: 4 copies of 2^(s-1) + binary digits of d-1, split until it has s terms.
# Also lists the moduli near 2^s where B is valid.
def ways(A, M):
    s = len(A); T = sum(A) % M
    w = [[0] * M for _ in range(s + 1)]; w[0][0] = 1
    for a in A:
        for c in range(1, s + 1):
            for r in range(M):
                w[c][r] = min(w[c][r] + w[c - 1][(r - a) % M], 2)
    return w[s][T]
def witness(s, d):
    T = [2 ** (s - 1)] * 4 + [1 << k for k in range(s) if (d - 1) >> k & 1]
    assert len(T) <= s
    while len(T) < s:                      # split the largest term > 1
        x = max(T); T.remove(x); T += [x // 2, x // 2]
    return sorted(T)
for s in range(4, 12):
    B = [2 ** k for k in range(s)]
    for d in range(1, 2 ** (s - 3)):
        M = 2 ** s + d; T = witness(s, d)
        assert all(t in B for t in T) and sum(T) % M == sum(B) % M and T != sorted(B)
    valid = [M for M in range(2 ** s - 3, 2 ** s + 2 ** (s - 3) + 1) if ways(B, M) == 1]
    print(f"s={s}: witness OK for all 1 <= d < {2**(s-3)}; B valid near 2^s at M = {valid}")
