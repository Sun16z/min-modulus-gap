import sys
# Usage: first write surv_<n>.txt (one-AP (DU) survivors among {a,b} + {2^j-2 : 5<=j<=n-2}) with r12_chk.c, e.g.
#   for each a<b<=29: echo "PRE a b tail" | ./r12_chk M 1 | grep "DU=1 oneAP=1" | sed "s/.*://" >> surv_<n>.txt
sys.path.insert(0,'.')
from r16_btm import modmargins
for n in range(8,13):
    M=2**(n-1)-1; r=n-4; bad=[]
    for line in open('surv_%d.txt'%n):
        W=[int(x) for x in line.split()]
        pp=sum(((w+2)%M) in W for w in W)
        s=sum(modmargins(W,M,r))
        if s<=0: bad.append((W[:2],s,pp))
    print(n,"sum<=0:",bad)
