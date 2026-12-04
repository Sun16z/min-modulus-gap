import itertools, collections
from math import gcd
exec(open('' + __import__('os').path.join(__import__('os').path.dirname(__file__), 'subsum.py') + '').read().split("for s in [3,4,5]")[0])
for s in [3,4,5,6]:
    M=2**s-1
    binaries={frozenset((u*2**i)%M for i in range(s)) for u in range(1,M) if gcd(u,M)==1}
    tot=0; nonbin=[]; nvalid=0
    for A in itertools.combinations(range(M),s):
        sums=collections.Counter()
        for k in range(s+1):
            for S in itertools.combinations(A,k): sums[sum(S)%M]+=1
        if len(sums)==M:   # 2^s sums hit all 2^s-1 residues
            tot+=1
            if frozenset(A) not in binaries: nonbin.append(A)
            if valid(A,M): nvalid+=1
        if s==6 and tot>0 and False: break
    print(f"s={s} M={M}: near-tilings={tot}, dilations of binary={len(binaries)}, non-binary={len(nonbin)} {nonbin[:3]}, valid among them={nvalid}")
    if s==5: break
