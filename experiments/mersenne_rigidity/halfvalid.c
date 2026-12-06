// Full Rule 1 ("half-validity"): competing multisets D (size n, sum = sum C mod M, D != 1).
// Covering pair: supp(D1) ∪ supp(D2) = C and D1 + D2 != 2·1. Count n-sets with 0 having no covering pair.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int n,M,C[12]; int X[200000][12]; int NX;
void gen(int i,int left,int*cur){ if(i==n-1){cur[i]=left; memcpy(X[NX++],cur,sizeof(int)*n); return;} for(int c=0;c<=left;c++){cur[i]=c; gen(i+1,left-c,cur);} }
long tested, surv; int B[12];
int isbin(void){ // affine image of {0,1,2,4,...}
  int inC[4096]; for(int i=0;i<M;i++) inC[i]=0; for(int i=0;i<n;i++) inC[C[i]]=1;
  for(int u=1;u<M;u++){ int g=u,h=M; while(h){int t=g%h; g=h; h=t;} if(g!=1) continue;
    for(int c0=0;c0<n;c0++){ int ok=1; for(int i=1;i<n&&ok;i++) if(!inC[(C[c0]+u*B[i])%M]) ok=0; if(ok) return 1; } } return 0; }
void rec(int k,int last){
  if(k==n){ tested++; long Q=0; for(int i=0;i<n;i++) Q+=C[i]; Q%=M;
    static unsigned sup[200000]; static int id[200000]; int nd=0;
    for(int r=0;r<NX;r++){ long s=0; int one=1; unsigned sp=0; for(int i=0;i<n;i++){ s+=(long)X[r][i]*C[i]; if(X[r][i]!=1) one=0; if(X[r][i]) sp|=1u<<i; } if(one||s%M!=Q) continue; sup[nd]=sp; id[nd]=r; nd++; }
    unsigned full=(1u<<n)-1; int cover=0;
    for(int p=0;p<nd&&!cover;p++) for(int q=p;q<nd;q++) if((sup[p]|sup[q])==full){ int anti=1; for(int i=0;i<n;i++) if(X[id[p]][i]+X[id[q]][i]!=2){anti=0;break;} if(!anti){cover=1;break;} }
    if(!cover){ surv++; if(!isbin()){ printf("non-binary half-valid:"); for(int i=0;i<n;i++) printf(" %d",C[i]); printf("\n"); } }
    return; }
  for(int x=last+1;x<M;x++){ C[k]=x; rec(k+1,x); } }
int main(int argc,char**argv){ n=atoi(argv[1]); M=(1<<(n-1))-1; int cur[12]; gen(0,n,cur); B[0]=0; for(int i=1;i<n;i++) B[i]=1<<(i-1);
  C[0]=0; rec(1,0); printf("n=%d M=%d multisets %d sets %ld half-valid %ld\n",n,M,NX,tested,surv); }
