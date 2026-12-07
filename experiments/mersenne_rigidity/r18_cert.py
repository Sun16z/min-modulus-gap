# Round-17 checks: SC4 finite certificate (r = 32, 33, 40), the n = 11 step-90 example (needs r12_chk.c as ./chk), and the minimal wrap cost E_min.
import subprocess
# 1) SC4 finite certificate at r = 32 (ChatGPT round 17, Theorem SC4)
def sc4(r):
    Q=1<<r; H=Q//2; B=1<<(r-14); M=8*Q-1; surv=[]
    for s in (1,-1):
        for t in range(1<<14, 1<<16):
            a=s*t*B; rej=False
            for z in [-2,-1]+list(range(1,14)):
                h=(Q-1-z*a)%M; a0=bin(h%H).count('1')+h//H
                if h>=r+1 and a0<=r+1 and -2<=z<=3*(r-a0)+1: rej=True; break
            if not rej: surv.append((s,t))
    return surv
for r in (32,33,40):
    print("r=%d SC4 survivors:"%r, sc4(r))
# 2) the n = 11 non-unit step example
M=1023; W=[92,182,362,419,647,722,836]
out=subprocess.run(['./chk',str(M),'1'],input="PRE "+" ".join(map(str,W))+"\n",capture_output=True,text=True,check=True).stdout
ch=[92]; [ch.append((2*ch[-1]-2)%M) for _ in range(6)]
import math
print("n=11 d=90 example:",out.strip()[:15],"chain ok",sorted(ch)==sorted(W),"gcd",math.gcd(90,M),"p2",sum(((w+2)%M) in W for w in W))
# 3) minimal wrap cost E_min (BFS shortest-path DAG), BN, BN4, BN mirror
def min_wrap(W,M):
    G=[1,-1]+list(W); D=[-1]*M; T=[set() for _ in range(M)]; D[0]=0; T[0]={0}; Q=[0]
    for u in Q:
        for g in G:
            v=(u+g)%M
            if D[v]<0: D[v]=D[u]+1; Q.append(v)
            if D[v]==D[u]+1:
                c=(u+g-v)//M; T[v].update(t+c for t in T[u])
    e=lambda t: abs(t)+2*(abs(t)==1)
    return sum(min(map(e,ts)) for ts in T)
for n in range(8,13):
    N=n-1; M=2**N-1; BN=[2**j-2 for j in range(3,N)]; BN4=[4]+[2**j-2 for j in range(4,N)]; r=n-4
    print("n=%d E_min BN %d BN4 %d mirror %d  (WC bound %d)"%(n,min_wrap(BN,M),min_wrap(BN4,M),min_wrap([M-w for w in BN],M),(r-2)*2**(r-1)+1))
