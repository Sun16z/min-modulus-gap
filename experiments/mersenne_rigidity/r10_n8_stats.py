# Usage: ./du_y 8 1 > all8.txt && python3 r10_n8_stats.py all8.txt   (notes §6.48)
import re
from collections import Counter
M=127
S=[]
for line in open(__import__('sys').argv[1]):
  m=re.match(r'(NONBIN|binary) W=\{(.*)\}',line)
  if m: S.append([int(v) for v in m.group(2).split(',')])
print('survivors',len(S))
binsets=set()
B=[0]+[2**i for i in range(7)]
for u in range(1,M):
  for c in range(M): binsets.add(frozenset((u*b+c)%M for b in B))
print('binary affine images',len(binsets))
dist=Counter(); three=Counter()
for W in S:
  C=set([M-1,0,1]+W)
  dist[8-max(len(C&F) for F in binsets)]+=1
  h3= 3 in W or M-3 in W
  par=any((w+2)%M in W for w in W)
  three[(h3, par)]+=1
  if not h3 and not par: print('neither',W)
print('d_bin',sorted(dist.items()))
print('(has ±3, has parallel)',dict(three))
C=[0,1,3,5,11,76,102,126]; W=sorted(set(C)-{126,0,1}); print('example in list', W in [sorted(x) for x in S], 'overlap', max(len(set(C)&F) for F in binsets))
