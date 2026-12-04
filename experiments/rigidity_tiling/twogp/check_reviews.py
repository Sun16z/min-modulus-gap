"""Checks of two outside claims (December 2026).
1. Mersenne last point: modulo M = 2^s - 1, every nonzero residue is a sum of exactly s
   elements (with repetition) of the chain {1, 2, ..., 2^(s-2)} for s >= 6; so a valid s-set
   containing that chain must have its last point at 2^(s-1).
2. {0, 2, 32, 48, 56, 60} mod 124 is valid, half-turn-free, and |U_b| = 62 for every anchor."""
import sys

def exact_s_sums(den, s, M):
    """residues reachable as sums of exactly s elements of den (with repetition)"""
    reach = {0}
    for _ in range(s):
        reach = {(r + d) % M for r in reach for d in den}
    return reach

def count_reps(A, M):
    s = len(A); t = sum(A) % M
    dp = [[0] * M for _ in range(s + 1)]; dp[0][0] = 1
    for x in A:
        for k in range(1, s + 1):
            prev, cur = dp[k - 1], dp[k]
            for r in range(M):
                cur[r] = min(2, cur[r] + prev[(r - x) % M])
    return dp[s][t]

print("1. Mersenne last point")
for s in range(5, 15):
    M = 2 ** s - 1
    den = [2 ** i for i in range(s - 1)]
    reach = exact_s_sums(den, s, M)
    missing = sorted(set(range(M)) - reach)
    # candidates z for the last point: valid needs sum(A) not representable without z
    cands = []
    for z in range(M):
        if z in den: continue
        A = den + [z]
        if (sum(A) % M) in reach and z not in [2 ** (s - 1)]:
            # a representation avoiding z exists unless it coincides with A itself (impossible: it avoids z)
            continue
        if count_reps(A, M) == 1:
            cands.append(z)
    print(f"  s={s}: residues missing from exact-s sums: {missing}; valid last points: {cands}")
    if s >= 11: break

print("2. U-bound counterexample")
M = 124; A = [0, 2, 32, 48, 56, 60]
print("  valid:", count_reps(A, M) == 1,
      " half-turn-free:", all((a - b) % M != M // 2 for a in A for b in A))
for b in A:
    D = [(a - b) % M for a in A if a != b]
    sig = {0}
    for d in D:
        sig |= {(x + d) % M for x in sig}
    U = set(sig)
    for d in D:
        U |= {(x - d) % M for x in sig}
    print(f"  anchor {b}: |Sigma|={len(sig)} |U_b|={len(U)}")
