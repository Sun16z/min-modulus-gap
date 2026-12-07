import sys
from collections import Counter
fn,M,y=sys.argv[1],int(sys.argv[2]),int(sys.argv[3])
lim=int(sys.argv[4]) if len(sys.argv)>4 else 10**9
szr=Counter(); szr1=Counter(); dd=Counter(); tot=0
for L in open(fn):
  if not L.startswith('PRE'): continue
  W=[int(v) for v in L.split()[1:]]; r=len(W); s=sum(W)%M
  G=[y%M,(-y)%M]+W; D=[99]*M; D[0]=0; fr=[0]; d=0
  while fr:
    d+=1; nf=[]
    for t in fr:
      for g in G:
        u=(t+g)%M
        if D[u]==99: D[u]=d; nf.append(u)
    fr=nf
  Hr=[z for z in range(M) if D[z]>r]; Hr1=[z for z in range(M) if D[z]>r+1]
  szr[len(Hr)]+=1; szr1[len(Hr1)]+=1
  for z in Hr: dd[(D[z], D[(2*s-z)%M])]+=1
  tot+=1
  if tot>=lim: break
print('prefixes',tot)
print('|H_r| :',sorted(szr.items())[:12],'... max',max(szr))
print('|H_{r+1}|:',sorted(szr1.items())[:12],'... max',max(szr1))
print('(D(b), D(2σ-b)) for b in H_r:',sorted(dd.items()))
