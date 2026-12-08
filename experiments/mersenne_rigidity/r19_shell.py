# Round-18 checks: Theorems BSH1, BSH2 (binary family shells), the integer base cases, HD2 shells (Theorem HDS), and ChatGPT's two non-(DU) examples. Needs r12_chk.c as ./chk.
import subprocess
from itertools import product
def bfs(W,M):
    G=[1,M-1]+list(W); D=[-1]*M; D[0]=0; q=[0]
    for u in q:
        for g in G:
            v=(u+g)%M
            if D[v]<0: D[v]=D[u]+1; q.append(v)
    return D
rel=lambda z,s,M: (z-s+M//2)%M-M//2
# BSH1 / BSH2 for the binary family
for n in range(8,16):
    N=n-1; M=2**N-1; r=n-4; W=[2**j-2 for j in range(3,N)]; s=sum(W)%M; D=bfs(W,M)
    H1={z for z in range(M) if D[z]>=r+2}; Hr={z for z in range(M) if D[z]>=r+1}
    pred1={(s+c)%M for c in (2,3,4,5)}|{(s+3-w)%M for w in W}
    far=[rel(z,s,M) for z in H1 if D[z]>r+2]
    P2={z for z in range(M) if D[z]<=2}; zs=(s+3)%M
    pred2={(zs-p)%M for p in P2}|{(s-1)%M,(s+7)%M}
    ok2 = (Hr==pred2) and len({(zs-p)%M for p in P2}&{(s-1)%M,(s+7)%M})==0 if n<=13 else None
    print("n=%d BSH1 %s |H_{r+1}|=%d (r+4=%d) far=%s | BSH2 %s |H_r|=%d |P2|=%d"%(n,H1==pred1,len(H1),r+4,far,ok2,len(Hr),len(P2)))
# integer base case k=5 (<=4 terms from {+-1,6,14,30})
reach=set()
for a in product(range(5),repeat=3):
    if sum(a)>4: continue
    v=6*a[0]+14*a[1]+30*a[2]; rest=4-sum(a)
    for t in range(-rest,rest+1): reach.add(v+t)
print("k=5 integer gaps in [0,62] with <=4 terms:",[x for x in range(63) if x not in reach])
# e_2(6): [0,126] minus <=4 terms from {+-1,6,14,30,62}
reach=set()
for a in product(range(5),repeat=4):
    if sum(a)>4: continue
    v=6*a[0]+14*a[1]+30*a[2]+62*a[3]; rest=4-sum(a)
    for t in range(-rest,rest+1): reach.add(v+t)
print("e_2(6) =",len([x for x in range(127) if x not in reach]))
# HD2 shells
print("HD2 |H_{r+1}| by l:")
for n in range(8,15):
    N=n-1; M=2**N-1; r=n-4; row=[]
    for l in range(3,N-1):
        W=[2**j-2 for j in range(3,N) if j!=l]+[2**l]; D=bfs(W,M); s=sum(W)%M
        H=[rel(z,s,M) for z in range(M) if D[z]>=r+2]; row.append((l,len(H),H if len(H)<=3 else None))
    print(" n=%d"%n,row)
# no-DU examples
for M,W in ((127,[77,81,86,120]),(255,[28,58,84,101,242])):
    r=len(W); D=bfs(W,M); P=[sum(1 for x in D if x<=j) for j in range(r+3)]
    out=subprocess.run(['./chk',str(M),'1'],input="PRE "+" ".join(map(str,sorted(W)))+"\n",capture_output=True,text=True,check=True).stdout.split(':')[0]
    print("no-DU example",W,"margins",[P[j]+P[r+2-j]-M for j in range(1,r+2)],out,"p2",sum(((w+2)%M) in W for w in W),"sigma",sum(W)%M)
