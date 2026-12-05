// Valid s-sets in (Z/2)^k x Z/M (M odd) with no order-2 differences (distinct residues mod M):
// for each s-subset C of Z/M (0 in C) and each colouring col: C -> (Z/2)^k (col[0] = 0),
// valid iff every Delta-relation d of C has sum_i d_i col_i != 0 in (Z/2)^k.
#include <stdio.h>
#include <stdlib.h>
int n, M, K, NX; int X[40000][12]; int C[12];
long long found=0;
void gen(int i,int left,int*cur){ if(i==n-1){cur[i]=left; int ok=0; for(int j=0;j<n;j++) if(cur[j]!=1) ok=1; if(ok){ for(int j=0;j<n;j++) X[NX][j]=cur[j]; NX++;} return;} for(int c=0;c<=left;c++){cur[i]=c; gen(i+1,left-c,cur);} }
int rel[40000], nr; int col[12];
int check(){ for(int q=0;q<nr;q++){ int r=rel[q]; int v=0; for(int i=0;i<n;i++) if((X[r][i]-1)&1) v^=col[i]; if(v==0) return 0; } return 1; }
int recc(int i){ if(i==n){ if(check()){ found++; if(found<=5){ printf("valid:"); for(int j=0;j<n;j++) printf(" (%d,%d)",col[j],C[j]); printf("\n"); } } return 0; }
  for(int c=0;c<(1<<K);c++){ col[i]=c; recc(i+1);} return 0; }
void rec(int k,int last){
  if(k==n){ int tot=0; for(int i=0;i<n;i++) tot=(tot+C[i])%M; nr=0;
    for(int r=0;r<NX;r++){ long s=0; for(int i=0;i<n;i++) s+=(long)X[r][i]*C[i]; if(s%M==tot) rel[nr++]=r; }
    col[0]=0; recc(1); return; }
  for(int x=last+1;x<M;x++){ C[k]=x; rec(k+1,x); } }
int main(int argc,char**argv){ n=atoi(argv[1]); M=atoi(argv[2]); K=atoi(argv[3]); int cur[12]; gen(0,n,cur); C[0]=0; rec(1,0);
  printf("s=%d M=%d k=%d |G|=%d found=%lld (2^s-2=%d)\n",n,M,K,M<<K,found,(1<<n)-2); }
