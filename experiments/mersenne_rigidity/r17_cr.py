# CR: rank range of binary addition.  R_l(h) = {wt(a+h)-wt(a) : 0<=a<2^l-h}; claim = [wt(h)-(v-u)_+, wt(h)]
# u = lowest 1-bit of h, v = highest 0-bit of h among positions 0..l-1 (v=-1 if none).
wt=lambda x: bin(x).count('1')
bad=0; tot=0
for l in range(1,13):
    for h in range(1,2**l):
        R={wt(a+h)-wt(a) for a in range(2**l-h)}
        u=(h&-h).bit_length()-1
        zeros=[i for i in range(l) if not h>>i&1]; v=max(zeros) if zeros else -1
        claim=set(range(wt(h)-max(v-u,0), wt(h)+1)); tot+=1
        if R!=claim: bad+=1; 
        if R!=claim and bad<5: print("mismatch l=%d h=%d R=%s claim=%s"%(l,h,sorted(R),sorted(claim)))
print("CR checked",tot,"pairs (l<=12), mismatches",bad)
