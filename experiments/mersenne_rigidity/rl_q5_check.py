# Check Lemma RL test-set claims, and Theorem Q5 by brute force at n=5 (M=15).
from itertools import combinations
def rl_failures(C, M, y):
    W = sorted(set(C) - {0, y, 2*y % M}); w = len(W)
    G = [(x-y) % M for x in W] + [(-y) % M, y % M]
    dp = [[0]*M for _ in range(w+2)]; dp[0][0] = 1
    for g in G:  # unbounded multiplicity: iterate k ascending, same g reusable
        for k in range(1, w+2):
            row, prev = dp[k], dp[k-1]
            for s in range(M):
                if prev[s]:
                    t = (s+g) % M; row[t] = min(2, row[t] + prev[s])
    bad = []
    for mask in range(1 << w):
        U = [W[i] for i in range(w) if mask >> i & 1]; k = len(U)
        s = sum(x-y for x in U) % M
        if sum(dp[j][s] for j in range(k+2)) != 1: bad.append(U)
    return bad
for C in ([0,1,7,61,64,69,93,111],[0,1,8,60,64,66,80,95],[0,1,8,50,51,64,110,112]):
    b = rl_failures(C,127,64); print(len(b), b[0])
assert not rl_failures([0,1,2,4,8,16],31,1)
# Q5 at n=5: M=15, y of order 5: y in {3,6,9,12}
M=15
for y in (3,6,9,12):
    tot=0; par=0
    base={0,y,2*y%M}
    rest=[x for x in range(M) if x not in base]
    for W in combinations(rest,2):
        C=sorted(base|set(W))
        if not rl_failures(C,M,y):
            tot+=1; par+= any((a+2*y)%M==b or (b+2*y)%M==a for a in W for b in W)
    print('y',y,'DU sets',tot,'with parallel pair',par)
