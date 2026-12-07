# Round 14 checks: BN4 core coverage e_K, BT0, and the W' family vs BN4 ball sizes; margins m_j.
import itertools, sys
def Q(core, L, lo, hi):
    # integers in [lo,hi] that are sums with cost sum(a_i)+|t| <= L, a_i >= 0 on core, t in Z
    best = {}
    def rec(i, s, c):
        if i == len(core):
            for t in range(-(L-c), L-c+1):
                v = s+t
                if lo <= v <= hi: best[v] = min(best.get(v, 99), c+abs(t))
            return
        a = 0
        while c+a <= L:
            rec(i+1, s+a*core[i], c+a); a += 1
    rec(0, 0, 0); return best
core = [4, 14, 30, 62]
b = Q(core, 6, 0, 126)
print("BN4 core: [0,126] minus Q(<=5):", [v for v in range(127) if b.get(v, 99) > 5])
print("BN4 core: [0,126] minus Q(<=6):", [v for v in range(127) if b.get(v, 99) > 6])
def balls(M, W):
    G = [1, M-1] + W; D = [-1]*M; D[0] = 0; q = [0]
    for u in q:
        for g in G:
            w = (u+g) % M
            if D[w] < 0: D[w] = D[u]+1; q.append(w)
    mx = max(D); P = [sum(1 for d in D if d <= j) for j in range(mx+1)]
    return P
def margins(M, W, r):
    P = balls(M, W); L = r+2; get = lambda j: P[min(j, len(P)-1)]
    return [get(j)+get(L-j)-M for j in range(1, L)]
for n in range(8, 14):
    N = n-1; M = 2**N-1; r = n-4
    BN = [2**k-2 for k in range(3, N)]
    BN4 = [4]+[2**k-2 for k in range(4, N)]
    Wp = [4, 10]+[2**k-2 for k in range(5, N)]
    mb, m4, mp = margins(M, BN, r), margins(M, BN4, r), margins(M, Wp, r)
    print(n, "BN", mb, sum(mb), "| BN4", m4, sum(m4), "| W'", mp, sum(mp), "| W' balls==BN4:", balls(M, Wp) == balls(M, BN4))
