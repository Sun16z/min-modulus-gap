# Usage: DUMPALL=1 ./lastlayer 8 1 | grep ^PRE > pre_8_1.txt && python3 r11_rh.py pre_8_1.txt 127 1   (notes §6.50)
# Reflected gaps: H = complement of the radius-(r+2) ball, RH = H ∩ (2σ − H_r), and the first k >= 2 killing each.
import sys
from collections import Counter
fn,M,y=sys.argv[1],int(sys.argv[2]),int(sys.argv[3])
Hsz=Counter(); RHsz=Counter(); killer=Counter(); tot=0; unc=0
for L in open(fn):
  W=[int(v) for v in L.split()[1:]]; r=len(W); s=sum(W)%M
  G=[y%M,(-y)%M]+W; D=[99]*M; D[0]=0; fr=[0]; d=0
  while fr and d<r+2:
    d+=1; nf=[]
    for t in fr:
      for g in G:
        u=(t+g)%M
        if D[u]==99: D[u]=d; nf.append(u)
    fr=nf
  tot+=1
  H2=[z for z in range(M) if D[z]>r+2]
  RH=[z for z in H2 if D[(2*s-z)%M]>r]
  Hsz[len(H2)]+=1; RHsz[len(RH)]+=1
  C={0,y%M,(-y)%M}|set(W)
  for z in RH:
    x=(z-s)%M
    if x in C: killer['x already in C']+=1; continue
    ks=[k for k in range(2,r+2) if D[(s-k*x)%M]<=r+1-k]
    killer[('k=%d'%ks[0]) if ks else 'NONE (legal!)']+=1
print(fn,'prefixes',tot)
print(' |H_{r+2}| (positions F0 misses):',sorted(Hsz.items()))
print(' |RH| (missed by both F0 and F1):',sorted(RHsz.items()))
print(' first k>=2 that kills an RH position:',dict(killer))
