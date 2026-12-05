// For each n-subset C of Z/M containing 0 and each balanced colouring O (2 <= |O| <= n-2, up to
// complement), find the parity-even Delta-relations x - 1 (x a size-n multiset, x != 1,
// sum x_i c_i = sum C mod M, sum_{i in O} (x_i - 1) even). Statistics of the simplest killer.
#include <stdio.h>
#include <stdlib.h>
int n, M, NX; int X[20000][10]; int C[10];
long long hmax[12], hsup[12], hmaxsup[12][12]; long long cnt=0;
void gen(int i,int left,int*cur){ if(i==n-1){cur[i]=left; int ok=0; for(int j=0;j<n;j++) if(cur[j]!=1) ok=1; if(ok){ for(int j=0;j<n;j++) X[NX][j]=cur[j]; NX++;} return;} for(int c=0;c<=left;c++){cur[i]=c; gen(i+1,left-c,cur);} }
int worstm=-1; int worstC[10], worstO;
void rec(int k,int last){
  if(k==n){
    int tot=0; for(int i=0;i<n;i++) tot=(tot+C[i])%M;
    static int rel[20000]; int nr=0;
    for(int r=0;r<NX;r++){ long s=0; for(int i=0;i<n;i++) s+=(long)X[r][i]*C[i]; if(s%M==tot) rel[nr++]=r; }
    for(int O=1;O<(1<<n);O++){ int pc=__builtin_popcount(O); if(pc<2||pc>n-2) continue; if(O&1) continue; // up to complement: 0 not in O
      int bm=99,bs=99;
      for(int q=0;q<nr;q++){ int r=rel[q]; int p=0,mx=0,sp=0; for(int i=0;i<n;i++){ if(O>>i&1) p+=X[r][i]-1; if(X[r][i]>mx) mx=X[r][i]; if(X[r][i]!=1) sp++; }
        if(((p%2)+2)%2==0){ if(mx<bm) bm=mx; if(sp<bs) bs=sp; } }
      if(bm==99){ printf("BALANCED VALID:"); for(int i=0;i<n;i++) printf(" %d",C[i]); printf(" O=%x\n",O); continue; }
      hmax[bm]++; hsup[bs]++; cnt++;
      if(bm>worstm){ worstm=bm; for(int i=0;i<n;i++) worstC[i]=C[i]; worstO=O; }
    }
    return; }
  for(int x=last+1;x<M;x++){ C[k]=x; rec(k+1,x); }
}
int main(int argc,char**argv){ n=atoi(argv[1]); M=atoi(argv[2]); int cur[10]; gen(0,n,cur);
  C[0]=0; rec(1,0);
  printf("n=%d M=%d pairs=%lld\nmin max-multiplicity of a killer:",n,M,cnt); for(int i=0;i<12;i++) if(hmax[i]) printf(" %d:%lld",i,hmax[i]);
  printf("\nmin support of a killer:"); for(int i=0;i<12;i++) if(hsup[i]) printf(" %d:%lld",i,hsup[i]);
  printf("\nworst: mult %d C=",worstm); for(int i=0;i<n;i++) printf(" %d",worstC[i]); printf(" O=%x\n",worstO); }
