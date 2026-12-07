# Round-16 checks: the n = 10 PS-C counterexample, the negative-core family R = {-8,-5} (Theorem NC), the d = 144 chain. Needs r12_chk.c compiled as ./chk.
import subprocess
from r16_btm import modmargins
def chk(W,M):
    out=subprocess.run(['./chk',str(M),'1'],input="PRE "+" ".join(map(str,W))+"\n",capture_output=True,text=True,check=True).stdout
    assert out.startswith("DU="); return out.split(':')[0].strip()
def balls(W,M):
    G=[1,M-1]+W; D=[-1]*M; D[0]=0; q=[0]
    for u in q:
        for g in G:
            w=(u+g)%M
            if D[w]<0: D[w]=D[u]+1; q.append(w)
    return [sum(1 for x in D if x<=j) for j in range(max(D)+1)], D
def p2(W,M): return sum(((w+2)%M) in W for w in W)
def legal_count(W,M,D):
    r=len(W); s=sum(W)%M; C=set([0,1,M-1]+W); c=0
    for x in range(M):
        if x in C: continue
        if D[(s+x)%M]<r+3: continue
        if all(D[(s-k*x)%M]>r+1-k for k in range(1,r+2)): c+=1
    return c
M=511; W=[30,62,126,254,503,506]
P,D=balls(W,M); m=modmargins(W,M,6)
print("n=10 CE:",chk(W,M),"p2",p2(W,M),"balls",P,"margins",m,"sum",sum(m),"legal last points",legal_count(W,M,D))
Wm=sorted((-w)%M for w in W); print(" mirror",Wm,chk(Wm,M))
print("NC family R={-8,-5} + {2^j-2: 5<=j<=N-1}:")
for n in range(8,17):
    N=n-1; M=2**N-1; W=sorted([M-8,M-5]+[2**j-2 for j in range(5,N)]); m=modmargins(W,M,n-4) if n<=14 else None
    print(" n=%d"%n,chk(W,M),"max",max(m) if m else '-',"sum",sum(m) if m else '-')
M=511; W=[7,63,128,142,258,286]; print("d=144 chain:",chk(W,M),"p2",p2(W,M),"sum",sum(modmargins(W,M,6)), sorted((144*2**i-2)%M for i in range(6))==sorted(W))
