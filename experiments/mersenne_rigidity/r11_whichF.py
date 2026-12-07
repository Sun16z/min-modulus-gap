# Usage: python3 r11_whichF.py unc8.txt   (input from lastlayer.c with DUMP=1; M = 127, y = 1)
import sys
from itertools import combinations
from collections import Counter
M,y=127,1
def Dball(W):
  G=[y,M-y]+list(W); D={0:0}; fr=[0]; d=0
  while fr:
    d+=1; nf=[]
    for t in fr:
      for g in G:
        u=(t+g)%M
        if u not in D: D[u]=d; nf.append(u)
    fr=nf
  return D
cnt=Counter(); lines=open(sys.argv[1]).read().split('\n')
for L in lines:
  if not L: continue
  a,b=L[4:].split('|'); W=[int(v) for v in a.split()]; X=[int(v) for v in b.split()]
  D=Dball(W); r=len(W)
  for x in X:
    kinds=set()
    for k in range(r+1):
      for U in combinations(W,k):
        s=sum(U)%M
        if D.get((s+x)%M,99)<=k+2: kinds.add('F0')
        for kk in range(1,k+2):
          if D.get((s-kk*x)%M,99)<=k+1-kk: kinds.add('F%d'%kk)
    cnt[tuple(sorted(kinds))]+=1
for k,v in cnt.most_common(): print(v,k)
