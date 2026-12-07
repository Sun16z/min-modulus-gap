# BT3 gap check: cores with J_8 <= 0 -> first K with J_K > 0, and a modular check (r12_chk.c compiled as ./chk) of n = 10 .. K+1.
from r16_btm import J, int_du, int_oneap, modmargins
import subprocess
surv=[]
for a in range(2,62):
    for b in range(a+1,62):
        for c in range(b+1,62):
            W=[a,b,c,62,126,254]
            if int_oneap(W) and int_du(W):
                j8=J(W,8)[0]
                if j8<=0: surv.append(((a,b,c),j8))
fixed={}; still=[]
for core,j8 in surv:
    Js=[j8]
    for k in range(9,13): Js.append(J(list(core)+[2**j-2 for j in range(6,k+1)],k)[0])
    pos=[8+i for i,x in enumerate(Js) if x>0]
    if pos: fixed[core]=(pos[0],Js)
    else: still.append((core,Js))
print("J_K>0 for some K<=12:",len(fixed),"| still nonpositive through K=12:",len(still))
for core,Js in still[:20]: print(core,Js)
# modular check of the stubborn ones: is the prefix a modular one-AP (DU) prefix, and what is sum m_j?
from collections import Counter
print("first K with J_K>0:",sorted(Counter(v[0] for v in fixed.values()).items()))
bad=[]; checked=0
for core,(K,Js) in fixed.items():
    for n in range(10,K+2):
        k=n-2; M=2**(n-1)-1; W=list(core)+[2**j-2 for j in range(6,k+1)]
        out=subprocess.run(['./chk',str(M),'1'],input="PRE "+" ".join(map(str,W))+"\n",capture_output=True,text=True,check=True).stdout
        assert out.startswith('DU='), out
        if "DU=1 oneAP=1" in out:
            checked+=1; s=sum(modmargins(W,M,n-4))
            if s<=0: bad.append((core,n,s))
print("modular one-AP (DU) cases below the certificate threshold:",checked,"| with sum m_j <= 0:",bad)
