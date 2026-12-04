# The "two-chain" family: A = {0, 1, 3} ∪ {M − 5(2^k − 1) : 1 ≤ k ≤ s − 3} modulo M = 5(2^(s−2) − 1).
# The elements ≡ 0 mod 5 form 5 × (binary chain of length s − 2) inside the index-5 subgroup.
# Empirically this is the first odd modulus after 2^s − 1 that carries a valid s-set (s = 5, 6, 7, 8).
def ways(A, M):
    s = len(A); T = sum(A) % M
    w = [[0] * M for _ in range(s + 1)]; w[0][0] = 1
    for a in A:
        for c in range(1, s + 1):
            for r in range(M):
                w[c][r] = min(w[c][r] + w[c - 1][(r - a) % M], 2)
    return w[s][T]
for s in range(4, 13):
    M = 5 * (2 ** (s - 2) - 1)
    A = [0, 1, 3] + [M - 5 * (2 ** k - 1) for k in range(1, s - 2)]
    print(s, M, f"{M / 2 ** s:.4f}", "valid" if ways(A, M) == 1 else "NOT valid")
