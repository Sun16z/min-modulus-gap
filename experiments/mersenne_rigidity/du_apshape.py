import sys,re,itertools
from collections import Counter
fn,n,Y=sys.argv[1],int(sys.argv[2]),int(sys.argv[3]); M=2**(n-1)-1
feat=Counter(); total=0
for line in open(fn):
    m=re.match(r'NONBIN W=\{(.*)\}',line)
    if not m: continue
    W=[int(v) for v in m.group(1).split(',')]; C=[M-Y,0,Y]+W; total+=1
    lab={M-Y:'E',Y:'E',0:'O'}
    A=[(x,y,z) for x,z in itertools.combinations(C,2) for y in C if y not in (x,z) and (x+z-2*y)%M==0 and {x,z}!={M-Y,Y}]
    roles=set()
    for x,y,z in A:
        roles.add(('mid-'+lab.get(y,'W'), ''.join(sorted(lab.get(t,'W') for t in (x,z)))))
    feat[tuple(sorted(roles))]+=1
print(fn,total)
for k,v in feat.most_common(8): print(v,k)
