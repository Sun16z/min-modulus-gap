# Verify ChatGPT round-12 claims: binary family (Thm BN), integer induction base, {k: 3 in F_k} = {2},
# Lemma CG formula, GB2 bound, section-6 examples.
import sys, itertools, random
sys.setrecursionlimit(10000)
def bfs(G,M):
    D=[None]*M; D[0]=0; fr=[0]; d=0
    while fr:
        d+=1; nf=[]
        for t in fr:
            for g in G:
                u=(t+g)%M
                if D[u] is None: D[u]=d; nf.append(u)
        fr=nf
    return D
def sb_du(W,M,y=1):
    # (DU) via incremental SB
    cur=[]
    for x in W:
        r=len(cur); s=sum(cur)%M; D=bfs([y%M,(-y)%M]+cur,M)
        if x in cur or x in (0,y%M,(-y)%M): return False
        if D[(s+x)%M]<r+3: return False
        for k in range(1,r+2):
            if D[(s-k*x)%M]<=r+1-k: return False
        cur.append(x)
    return True
def aps(C,M):
    S=set(C); inv2=(M+1)//2; c=0
    for a,b in itertools.combinations(C,2):
        if (a+b)*inv2%M in S: c+=1
    return c
# 1. Binary family
for n in range(8,17):
    N=n-1; M=2**N-1; r=N-3; W=[2**k-2 for k in range(3,N)]; s=sum(W)%M
    D=bfs([1,M-1]+W,M)
    H=[z for z in range(M) if D[z]>r+2]
    RH=[z for z in H if D[(2*s-z)%M]>r]
    Fk=[k for k in range(0,r+2) if (k==0 and D[(s+3)%M]<=r+2) or (k>=1 and D[(s-3*k)%M]<=r+1-k)]
    du=sb_du(W,M) if n<=13 else 'skip'
    print('n',n,'DU',du,'APs',aps([M-1,0,1]+W,M),'H',H,'sigma+3',(s+3)%M,'RH',RH,'{k: 3 in F_k}',Fk)
# 2. integer induction base k=4: Q_4 covers [0,30] minus {23}
G=[-1,1,6,14]; Q=set()
for L in range(0,5):
    for combo in itertools.combinations_with_replacement(G,L): Q.add(sum(combo))
print('base: missing in [0,30]:',[z for z in range(31) if z not in Q])
# integer induction up to k=12 directly
for k in range(4,13):
    G=[-1,1]+[2**j-2 for j in range(3,k+1)]
    # integer BFS limited to k steps, range bounded
    lo,hi=-2*(2**(k+1)),2*(2**(k+1)); D={0:0}; fr=[0]
    for d in range(1,k+1):
        nf=[]
        for t in fr:
            for g in G:
                u=t+g
                if lo<=u<=hi and u not in D: D[u]=d; nf.append(u)
        fr=nf
    miss=[z for z in range(0,2**(k+1)-1) if z not in D]
    assert miss==[2**(k+1)-1-2*k], (k,miss)
print('integer induction claim holds for k=4..12')
