# Usage: python3 r11_sb_check.py   (notes §6.50: Single Ball lemma, sigma-uniqueness <=> (DU), DB identity,
#        each tested against the direct (DU) definition on random (DU)-prefixes mod 31 and 63)
import random, sys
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
def balls(W,M,y,jmax):
  G=[y%M,(-y)%M]+list(W); D={0:0}; fr=[0]; d=0
  while fr and d<jmax:
    d+=1; nf=[]
    for t in fr:
      for g in G:
        u=(t+g)%M
        if u not in D: D[u]=d; nf.append(u)
    fr=nf
  return D
def P(D,j): return {t for t,v in D.items() if v<=j}
def sb_ok(W,M,y,x):
  r=len(W); s=sum(W)%M; D=balls(W,M,y,r+3)
  if D.get((s+x)%M,99)<=r+2: return False
  for k in range(1,r+2):
    if D.get((s-k*x)%M,99)<=r+1-k: return False
  return True
def sigma_unique(W,M,y):
  # sigma has no multiset rep of length <= r+1 other than W itself
  r=len(W); s=sum(W)%M; G=[y%M,(-y)%M]+list(W)
  from itertools import combinations_with_replacement as cwr
  target=tuple(sorted(W))
  for L in range(r+2):
    for V in cwr(G,L):
      if sum(V)%M==s and tuple(sorted(V))!=target: return False
  return True
if __name__ == "__main__":
  random.seed(7)
  bad_sb=bad_sig=bad_db=tests=pre=0
  for M,ys in ((31,[1]),(63,[1,9,3])):
    for y in ys:
      for trial in range(40):
        W=[]; target=random.choice([2,3])
        tries=0
        while len(W)<target and tries<2000:
          tries+=1; x=random.randrange(M)
          if x in W or x in (0,y,M-y): continue
          if du_direct(W+[x],M,y): W.append(x)
        if len(W)<1: continue
        pre+=1
        # sigma-uniqueness <=> DU (test on W and on random non-DU sets too)
        for V in (W, W[:-1]+[random.randrange(1,M)]):
          if len(set(V))<len(V) or any(v in (0,y,M-y) for v in V): continue
          if du_direct(V,M,y)!=sigma_unique(V,M,y): bad_sig+=1; print('SIG MISMATCH',M,y,V)
        # SB-EX vs direct
        for x in range(M):
          if x in W or x in (0,y,M-y): continue
          tests+=1
          if du_direct(W+[x],M,y)!=sb_ok(W,M,y,x): bad_sb+=1; print('SB MISMATCH',M,y,W,x)
        # DB identity
        r=len(W); s=sum(W)%M; D=balls(W,M,y,r+2)
        B={}
        for k in range(r+1):
          for U in combinations(W,k): B.setdefault(k,set()).add(sum(U)%M)
        for j in range(r+2):
          for k in range(r+2-j):
            lhs=P(D,j)&{(s-t)%M for t in P(D,k)}
            rhs=set().union(*[B.get(i,set()) for i in range(max(0,r-k),min(j,r)+1)]) if r-k<=j else set()
            if lhs!=rhs: bad_db+=1; print('DB MISMATCH',M,y,W,j,k)
  print('prefixes',pre,'SB tests',tests,'SB mismatches',bad_sb,'sigma-uniq mismatches',bad_sig,'DB mismatches',bad_db)
