# Round 15 checks: Theorem BTM (integer certificate J_k) and BT2 (all two-point low cores {a,b}, 2<=a<b<=29).
from itertools import combinations_with_replacement as cwr
from collections import deque
import sys
def intdist(W, M):
    # d(z) = min sum a_w + |t| over z = sum a_w w + t (a_w >= 0), z in [0, M-1]; BFS on [0, M+60]
    top = M+60; d = [-1]*(top+1); d[0] = 0; Q = deque([0])
    while Q:
        u = Q.popleft()
        for g in [1, -1]+W:
            v = u+g
            if 0 <= v <= top and d[v] < 0: d[v] = d[u]+1; Q.append(v)
    return d
def J(W, k):
    M = 2**(k+1)-1; d = intdist(W, M)
    # window check (ChatGPT round 16): if every distance is <= 61, every shortest word fits in [0, M+60]
    assert max(d[:M]) <= 61, 'BFS window too small'
    return (k+1)*M-2*sum(d[:M])-2, d
def int_du(W):
    r = len(W); s = sum(W); cnt = 0
    for m in range(r+2):
        for c in cwr(W, m):
            t = s-sum(c)
            if m+abs(t) <= r+1: cnt += 1
    return cnt == 1
def int_oneap(W):
    C = [-1, 0, 1]+list(W); S = set(C)
    return sum(2*c-a in S for c in C for a in C if a != c) == 2
def modmargins(W, M, r):
    G = [1, M-1]+W; D = [-1]*M; D[0] = 0; q = [0]
    for u in q:
        for g in G:
            w = (u+g) % M
            if D[w] < 0: D[w] = D[u]+1; q.append(w)
    P = [sum(1 for x in D if x <= j) for j in range(r+3)]
    return [P[j]+P[r+2-j]-M for j in range(1, r+2)]
tail = lambda K, k: [2**j-2 for j in range(K, k+1)]
if __name__ == "__main__":
    cores = [(a, b) for a in range(2, 30) for b in range(a+1, 30)]
    print("cores", len(cores))
    surv = []; Js = {}
    for a, b in cores:
        W = [a, b]+tail(5, 8)
        if int_du(W) and int_oneap(W): surv.append((a, b)); Js[(a, b)] = J(W, 8)[0]
    print("integer DU + one AP at k=8:", len(surv))
    neg = [c for c in surv if Js[c] <= 0]; pos = sorted(Js[c] for c in surv if Js[c] > 0)
    print("J8<=0:", [(c, Js[c]) for c in neg], "| min positive J8:", pos[0], "| count positive:", len(pos))
    print("some J8:", {c: Js[c] for c in [(6,14),(4,10),(4,14),(5,8),(4,11),(6,9),(5,14),(11,14),(4,16)] if c in Js})
    # BTM2 recursion and BTM1 on survivors for k = 9..11 (n = 11..13)
    bad2 = bad1 = 0; prev = {c: Js[c] for c in surv}
    for k in range(9, 12):
        M = 2**(k+1)-1; r = k-2
        for c in surv:
            W = list(c)+tail(5, k); Jk, d = J(W, k)
            dprev = intdist(list(c)+tail(5, k-1), 2**k-1)[2**k-2]
            if Jk < 2*prev[c]+k-11+2*dprev: bad2 += 1
            if k <= 10:
                if sum(modmargins(W, M, r)) < Jk: bad1 += 1
            prev[c] = Jk
        print("k=%d: BTM2 violations %d, BTM1 violations (k<=10) %d, min J over non-BN %d" % (k, bad2, bad1, min(prev[c] for c in surv if c != (6, 14))))
