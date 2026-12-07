# Verify ChatGPT round 13: BN4 (n=8..16), Q_5^(2) base case, DU enumeration in 6.1, n=7 MD table, BS1 table.
import itertools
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
def Dd(W,M,L,dmax):
    # least length with subset + <= d duplicated pairs + ±1 (y=1)
    r=len(W); INF=10**9; D0=[INF]*M
    for U in range(1<<r):
        ss=sum(W[i] for i in range(r) if U>>i&1)%M; hh=bin(U).count('1')
        for t in range(-(L-hh),L-hh+1):
            z=(ss+t)%M; c=hh+abs(t)
            if c<D0[z]: D0[z]=c
    out=[D0]
    for d in range(1,dmax+1):
        P=out[-1]; N=[min([P[z]]+[P[(z-2*w)%M]+2 for w in W]) for z in range(M)]
        out.append(N)
    return out
def sb_du(W,M):
    cur=[]
    for x in W:
        r=len(cur); s=sum(cur)%M; D=bfs([1,M-1]+cur,M)
        if x in cur or x in (0,1,M-1) or D[(s+x)%M]<r+3: return False
        if any(D[(s-k*x)%M]<=r+1-k for k in range(1,r+2)): return False
        cur.append(x)
    return True
def aps(C,M):
    S=set(C); inv2=(M+1)//2
    return sum(1 for a,b in itertools.combinations(C,2) if (a+b)*inv2%M in S)
for n in range(8,17):
    N=n-1; M=2**N-1; r=N-3; V=[4]+[2**k-2 for k in range(4,N)]; s=sum(V)%M; L=r+2
    D=bfs([1,M-1]+V,M); H=[z for z in range(M) if D[z]>L]; RH=[z for z in H if D[(2*s-z)%M]>r]
    Ds=Dd(V,M,L,3); K2=[z for z in range(M) if Ds[2][z]>L]; K3=[z for z in range(M) if Ds[3][z]>L]
    print(n,'DU',sb_du(V,M) if n<=12 else '-','APs',aps([M-1,0,1]+V,M),'K2',K2,'sigma+6',(s+6)%M,'K3',K3,'H',H,'RH',RH, 'sigma=M-(2N+3)', s==M-(2*N+3))
# base case Q_5^(2): integers, generators -1,1,4,14,30, at most 5 terms, at most 2 duplicated pairs
G=[4,14,30]; Q=set()
for c in itertools.product(range(6),repeat=3):
    a=sum(c)
    if a>5 or sum(x//2 for x in c)>2: continue
    base=sum(ci*g for ci,g in zip(c,G))
    for t in range(-(5-a),5-a+1): Q.add(base+t)
print('Q5(2) missing in [0,62]:',[z for z in range(63) if z not in Q])
# 6.1 enumeration: w in 2..4, e+b+|t|<=w-2, m=2w+3+4b+t-2e, wt(m)=w, m>=7+6b+t+2|t|
sols=[]
for w in range(2,5):
  for b in range(0,w-1):
    for e in range(0,w-1):
      for t in range(-(w-2),w-1):
        if e+b+abs(t)>w-2: continue
        m=2*w+3+4*b+t-2*e
        if m>0 and bin(m).count('1')==w and m>=7+6*b+t+2*abs(t): sols.append((w,b,t,e,m))
print('6.1 cases (w,b,t,e,m):',sols)
