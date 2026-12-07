import sys, re, itertools
from collections import Counter
fn, n, Y = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]); M = 2**(n-1)-1
sets = []
for line in open(fn):
    m = re.match(r'(NONBIN|binary) W=\{(.*)\}', line)
    if m: sets.append((m.group(1), [M-Y,0,Y]+[int(v) for v in m.group(2).split(',')]))
def rels(C):
    k=len(C); R=set()
    for ai,a in enumerate(C):
        others=[i for i in range(k) if i!=ai]
        bysum={}
        for r in range(len(others)+1):
            for U in itertools.combinations(others,r):
                s=sum((C[i]-a) for i in U)%M
                bysum.setdefault(s,[]).append(frozenset(U))
        for s,L in bysum.items():
            for U,V in itertools.combinations(L,2):
                if U&V: continue
                vec=[0]*k
                for i in U: vec[i]+=1
                for i in V: vec[i]-=1
                vec[ai]+=len(V)-len(U)
                for v in (vec,[-x for x in vec]):
                    if min(v)>=-1 and any(v): R.add(tuple(v))
    return R
def aps(C):
    S=set(C); return sum(1 for x,z in itertools.combinations(C,2) for y in C if y not in (x,z) and (x+z-2*y)%M==0)
stats=Counter()
for tag,C in sets:
    R=list(rels(C)); N=[frozenset(i for i,x in enumerate(r) if x<0) for r in R]
    viol=None
    for i in range(len(R)):
        for j in range(i+1,len(R)):
            if not (N[i]&N[j]) and tuple(-x for x in R[i])!=R[j]:
                viol=(R[i],R[j]); break
        if viol: break
    na=aps(C)
    stats[(tag,na,viol is not None)]+=1
    if tag=='NONBIN' and na==1 and viol is None: print('ONE-AP SURVIVOR',C)
for k,v in sorted(stats.items()): print(k,v)
