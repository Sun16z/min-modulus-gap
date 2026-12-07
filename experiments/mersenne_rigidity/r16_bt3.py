# BT3 certificate: three-point low cores {a,b,c}, 2<=a<b<c<=61, tail {2^j-2 : 6<=j<=n-2}.
from r16_btm import J, int_du, int_oneap
tot=0; s8=[]; 
for a in range(2,62):
    for b in range(a+1,62):
        for c in range(b+1,62):
            W=[a,b,c,62,126,254]; tot+=1
            if int_oneap(W) and int_du(W): s8.append(((a,b,c),J(W,8)[0]))
pos8=[x for x in s8 if x[1]>0]; neg8=[x for x in s8 if x[1]<=0 and x[0]!=(6,14,30)]
j9=[(c,J(list(c)+[62,126,254,510],9)[0]) for c,_ in neg8]
print("cores",tot,"| integer one-AP (DU) at k=8:",len(s8),"| J8>0:",len(pos8),"min",min(x[1] for x in pos8),
      "| J8<=0 non-binary:",len(neg8),"-> J9 min",min(x[1] for x in j9),"| binary core J8:",[x[1] for x in s8 if x[0]==(6,14,30)])
