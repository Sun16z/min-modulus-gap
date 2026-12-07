# Usage: python3 r11_examples.py   (notes §6.50: ChatGPT's three example prefixes)
import sys, itertools
from r11_sb_check import du_direct, balls, sb_ok
from collections import Counter
def napc(C,M): return sum(1 for a,b in itertools.combinations(C,2) for c in C if c not in (a,b) and (a+b-2*c)%M==0)
for M,W in ((127,[8,12,14,62]),(127,[30,70,119,121]),(255,[7,52,71,110,112])):
  y=1; r=len(W); C=[M-1,0,1]+W
  m=Counter(); T=0
  for al in itertools.product((-1,0,1),repeat=r):
    s=sum(a*w for a,w in zip(al,W))%M; d=sum(al); R=1+abs(d-1); T+=2*R+1
    for t in range(-R,R+1): m[(s+t*y)%M]+=1
  missing=[x for x in range(M) if m[x]==0]
  Om=sum(v-1 for v in m.values() if v>1); P2=sum(v*(v-1)//2 for v in m.values())
  D=balls(W,M,y,r+3); sizes=[sum(1 for v in D.values() if v<=j) for j in range(r+4)]
  legal=[x for x in range(M) if x not in C and sb_ok(W,M,y,x)]
  print(M,W,'DU',du_direct(W,M,y),'APs',napc(C,M),'T',T,'covered',M-len(missing),'missing',missing,'Omega',Om,'P2',P2,'balls',sizes,'legal ext',legal)
print('Type IV:', (70+2*119)%127, (2*30+121)%127, ' 12+16=2*14:', (12+16)%127==(2*14)%127)
