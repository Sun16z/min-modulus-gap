// For every n-subset C of Z/M with 0 in C and every balanced colouring O (2 <= |O| <= n-2, up to
// complement), find the least cap c such that some parity-even Delta-relation x - 1 has all
// multiplicities x_i <= c. Usage: ./killers2 n M [maxcap]. Incremental partial sums.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define MAXX 4000
int n, M, NX, CAP; int X[MAXX][10]; int xmax[MAXX]; int xthree[MAXX]; unsigned xpar[MAXX]; // xpar: bitmask of odd (x_i - 1)
int C[10]; int part[10][MAXX];
long long hist[12], pairs, nC; int worst=-1;
void gen(int i,int left,int*cur){ if(i==n-1){cur[i]=left; int ok=0,mx=0; for(int j=0;j<n;j++){ if(cur[j]!=1) ok=1; if(cur[j]>mx) mx=cur[j]; }
    if(ok && mx<=CAP){ unsigned p=0; for(int j=0;j<n;j++){ X[NX][j]=cur[j]; if(((cur[j]-1)&1)) p|=1u<<j; } xmax[NX]=mx; xpar[NX]=p; { int t=0; for(int j=0;j<n;j++) if(cur[j]==3) t++; xthree[NX]=t; } NX++; } return; }
  for(int c=0;c<=left;c++){cur[i]=c; gen(i+1,left-c,cur);} }
int cols[256], ncols;
void leaf(void){
  int tot=0; for(int i=0;i<n;i++) tot+=C[i]; tot%=M;
  int rel[MAXX], nr=0; for(int r=0;r<NX;r++) if(part[n-1][r]%M==tot) rel[nr++]=r;
  nC++;
  for(int q=0;q<ncols;q++){ unsigned O=cols[q]; int best=99;
    for(int k=0;k<nr;k++){ int r=rel[k]; if(__builtin_popcount(xpar[r]&O)%2==0 && xthree[r]<best) best=xthree[r]; }
    pairs++;
    if(best==99){ printf("NO KILLER with cap %d: C=",CAP); for(int i=0;i<n;i++) printf(" %d",C[i]); printf(" O=%x\n",O); fflush(stdout); }
    else { hist[best]++; if(best>worst){ worst=best; printf("new worst #3s %d: C=",best); for(int i=0;i<n;i++) printf(" %d",C[i]); printf(" O=%x\n",O); fflush(stdout);} }
  } }
void rec(int k,int last){
  if(k==n){ leaf(); return; }
  for(int x=last+1;x<M;x++){ C[k]=x; for(int r=0;r<NX;r++) part[k][r]=part[k-1][r]+X[r][k]*x; rec(k+1,x); } }
int main(int argc,char**argv){ n=atoi(argv[1]); M=atoi(argv[2]); CAP=argc>3?atoi(argv[3]):n; int cur[10]; gen(0,n,cur);
  for(int O=1;O<(1<<n);O++){ int pc=__builtin_popcount(O); if(pc<2||pc>n-2||(O&1)) continue; cols[ncols++]=O; }
  C[0]=0; for(int r=0;r<NX;r++) part[0][r]=0; rec(1,0);
  printf("n=%d M=%d cap<=%d: multisets=%d sets=%lld pairs=%lld\nleast number of triples needed:",n,M,CAP,NX,nC,pairs); for(int i=0;i<12;i++) if(hist[i]) printf(" %d:%lld",i,hist[i]); printf("\n"); }
