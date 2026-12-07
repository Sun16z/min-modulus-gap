# Usage: python3 r10_ex_check.py   (notes §6.48: Lemma EX vs direct (DU), M = 31 example)
import random
from itertools import combinations
def du_direct(W,M,y):
  C=[(-y)%M,y%M,0]+list(W)
  k=len(C)
  for r in range(1,k-1):
    for N in combinations(range(2,k),r):
      s=sum(C[i] for i in N)%M; rest=[C[i] for i in range(k) if i not in N]
      R={0}
      for _ in range(r): R={(a+b)%M for a in R for b in rest}
      if s in R: return False
  return True
def Dball(W,M,y):
  G=[y%M,(-y)%M]+list(W); D={0:0}; fr=[0]; d=0
  while fr:
    d+=1; nf=[]
    for t in fr:
      for g in G:
        u=(t+g)%M
        if u not in D: D[u]=d; nf.append(u)
    fr=nf
  return D
def ex_ok(W,M,y,x):
  D=Dball(W,M,y); r=len(W)
  P=lambda j:{t for t,v in D.items() if v<=j}
  for k in range(r+1):
    for U in combinations(W,k):
      s=sum(U)%M
      if any((t-s)%M==x for t in P(k+2)): return False      # F0
      for kk in range(1,k+2):
        if any((s-t)%M==(kk*x)%M for t in P(k+1-kk)): return False
  return True
# M=31 example
M,y=31,1; W0=[4,6]
assert du_direct(W0,M,y)
legal=[x for x in range(M) if x not in (0,1,30,4,6) and du_direct(W0+[x],M,y)]
print('M=31 legal ext of {4,6}:',legal)
# EX vs direct on random DU prefixes
random.seed(1); bad=0; tests=0
for M in (31,63):
  for y in ([1] if M==31 else [1,9,3]):
    for trial in range(60):
      W=[]
      while len(W)<random.choice([1,2,3]):
        x=random.randrange(M)
        if x in W or x in (0,y,M-y): continue
        if du_direct(W+[x],M,y): W.append(x)
      for x in range(M):
        if x in W or x in (0,y,M-y): continue
        tests+=1
        if du_direct(W+[x],M,y)!=ex_ok(W,M,y,x): bad+=1; print('MISMATCH',M,y,W,x)
print('EX vs direct tests',tests,'mismatches',bad)
