# Usage: python3 r10_order15_check.py   (notes §6.48: order-15 cost table, mod-17 enumeration)
import itertools, re
from itertools import combinations, combinations_with_replacement as cwr
# --- 1. order-15 compensation table (units of y, mod 15)
P=[4,6]; G=[-1,1,4,6]
c={}
for ku in range(3):
  for U in combinations(P,ku):
    for kv in range(8):
      for V in cwr(G,kv):
        t=(sum(U)-sum(V))%15
        c[t]=min(c.get(t,99),kv-ku)
print('cost table', {t:c[t] for t in range(15)})
print('claim', all(c[t]<=1 for t in range(15)) and all(c[t]<=0 for t in range(15) if t not in (1,14)))
# --- 2. mod-17 enumeration
def qcheck(R,N):
  B={}
  for k in range(len(R)+1):
    for U in combinations(R,k):
      t=sum(U)%N
      if t in B: return False,False
      B[t]=k
  for k in range(len(R)+1):
    for V in cwr(R,k):
      t=sum(V)%N
      if t in B and k<=B[t] and len(set(V))<k: return True,False
  return True,True
d=v=tot=0
for R in combinations(range(1,17),4):
  tot+=1; a,b=qcheck(R,17); d+=a; v+=b
print('mod17', tot, d, v)
