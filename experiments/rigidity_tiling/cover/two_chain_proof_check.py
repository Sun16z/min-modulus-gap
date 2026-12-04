# Checks of the steps in the hand proof that the two-chain set is valid.
# Normalised form: A' = -(A - 5) = {2, 4} ∪ 5·{1, 2, ..., 2^(m-1)} modulo M = 5(2^m - 1), m = s - 2.
import itertools
def ways(A, M):
    s = len(A); T = sum(A) % M
    w = [[0] * M for _ in range(s + 1)]; w[0][0] = 1
    for a in A:
        for c in range(1, s + 1):
            for r in range(M): w[c][r] = min(w[c][r] + w[c - 1][(r - a) % M], 2)
    return w[s][T]
def affine_equal(A, B, M):
    from math import gcd
    SB = set(x % M for x in B)
    return any({(u * a + t) % M for a in A} == SB for u in range(1, M) if gcd(u, M) == 1 for t in range(M))
for m in range(2, 7):
    M = 5 * (2 ** m - 1); s = m + 2
    A = [0, 1, 3] + [M - 5 * (2 ** k - 1) for k in range(1, s - 2)]
    A2 = [2, 4] + [5 * 2 ** k for k in range(m)]
    assert sorted({(-(a - 5)) % M for a in A}) == sorted(x % M for x in A2)
    assert ways(A2, M) == 1
# Cyclic weight lemma: a multiset of T powers 2^k (k < m) summing to r mod 2^m - 1 has T >= wt(r),
# where wt is the binary weight of the representative in [0, 2^m - 2]; and T = m, r = 0 forces all distinct.
for m in range(2, 8):
    Q = 2 ** m - 1
    for T in range(0, m + 3):
        for combo in itertools.combinations_with_replacement(range(m), T):
            r = sum(2 ** k for k in combo) % Q
            assert T >= bin(r).count("1"), (m, combo)
            if r == 0 and T == m: assert sorted(combo) == list(range(m)), (m, combo)
            if r == 0 and 0 < T < m: raise AssertionError((m, combo))
print("normalisation, validity (m = 2..6) and the cyclic weight lemma (m = 2..7) all check out")
