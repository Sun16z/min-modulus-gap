# Usage: DUMPALL=1 ./lastlayer 8 1 | grep ^PRE > pre_8_1.txt && python3 r11_p2_check.py pre_8_1.txt 127 1   (notes §6.50)
import sys
from math import comb
from collections import Counter
fn,M,y=sys.argv[1],int(sys.argv[2]),int(sys.argv[3])
bad=0; tot=0; hist=Counter()
for L in open(fn):
  W=[int(v) for v in L.split()[1:]]; r=len(W)
  G=[y%M,(-y)%M]+W
  P1={0}|set(G); P2=set(P1)|{(a+b)%M for a in G for b in G}
  p2=sum(1 for w in W if (w+2*y)%M in W)
  pred=r+2+comb(r+3,2)-p2
  tot+=1; hist[p2]+=1
  if len(P2)!=pred: bad+=1
print(fn,'prefixes',tot,'P2 formula failures',bad,'parallel-pair counts',dict(hist))
