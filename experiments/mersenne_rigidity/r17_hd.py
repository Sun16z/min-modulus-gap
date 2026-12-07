# Round-16 checks: Lemma BJ (J_k of the binary family), Theorem HD2 (high +2 defect) and single-point replacements. Needs r12_chk.c compiled as ./chk.
import subprocess, sys

from r16_btm import J, modmargins
def chk(W,M):
    out=subprocess.run(['./chk',str(M),'1'],input="PRE "+" ".join(map(str,W))+"\n",capture_output=True,text=True,check=True).stdout
    assert out.startswith("DU="); return out.startswith("DU=1 oneAP=1")
p2=lambda W,M: sum(((w+2)%M) in W for w in W)
print("BJ: J_k(B_k), -k-13:",[(k,J([2**j-2 for j in range(3,k+1)],k)[0],-k-13) for k in range(4,13)])
B8=[2**j-2 for j in range(3,9)]
print("HD2 J_8 for l=3..8:",[(l,J([x if x!=2**l-2 else 2**l for x in B8],8)[0]) for l in range(3,9)])
print("HD2 family T_{N,l}:")
for n in range(8,15):
    N=n-1; M=2**N-1; res=[]
    for l in range(3,N-1):
        W=[2**j-2 for j in range(3,N) if j!=l]+[2**l]
        ok=chk(sorted(W),M); s=sum(modmargins(W,M,n-4)) if n<=13 else None
        res.append((l,int(ok),p2(W,M),s))
    print(" n=%d"%n,"all DU+oneAP:",all(x[1] for x in res),"p2 all 0:",all(x[2]==0 for x in res),"sums:",[x[3] for x in res])
print("single-point replacements, delta in [-12,12]:")
for n in range(8,12):
    N=n-1; M=2**N-1; BN=[2**j-2 for j in range(3,N)]; cnt=0; mn=None; who=None; seen=set()
    for i in range(len(BN)):
        for d in range(-12,13):
            if d==0: continue
            W=BN[:]; W[i]=(W[i]+d)%M
            if len(set(W))<len(W) or any(w in (0,1,M-1) for w in W): continue
            key=tuple(sorted(W))
            if key in seen: continue
            seen.add(key)
            if p2(W,M)==0 and chk(sorted(W),M):
                cnt+=1; s=sum(modmargins(W,M,n-4))
                if mn is None or s<mn: mn=s; who=(BN[i],d)
            
    print(" n=%d survivors %d min sum %s at %s"%(n,cnt,mn,who))
