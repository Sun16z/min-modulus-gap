// Valid n-subsets (containing 0) of a finite abelian group Z/m1 x Z/m2 x Z/m3 (orders given).
// Validity: no size-n multiset of elements of A other than A has the same sum.
// Usage: ./odd_groups n m1 m2 m3   -> count of valid n-sets with 0 in A, plus an example.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static int n, m[3], G, A[16];
static int add(int x, int y){ int a0=x%m[0], a1=(x/m[0])%m[1], a2=x/(m[0]*m[1]);
  int b0=y%m[0], b1=(y/m[0])%m[1], b2=y/(m[0]*m[1]);
  return (a0+b0)%m[0] + m[0]*((a1+b1)%m[1]) + m[0]*m[1]*((a2+b2)%m[2]); }
static unsigned char W[16][4096];
static int valid(void){
  for(int c=0;c<=n;c++) memset(W[c],0,G); W[0][0]=1;
  for(int i=0;i<n;i++) for(int c=1;c<=n;c++) for(int r=0;r<G;r++) if(W[c-1][r]){
    int t=add(r,A[i]); int v=W[c][t]+W[c-1][r]; W[c][t]=v>2?2:v; }
  int T=0; for(int i=0;i<n;i++) T=add(T,A[i]);
  return W[n][T]==1;
}
// note: the DP above processes items one by one with unbounded copies via increasing c order
int main(int argc,char**argv){
  n=atoi(argv[1]); m[0]=atoi(argv[2]); m[1]=atoi(argv[3]); m[2]=atoi(argv[4]); G=m[0]*m[1]*m[2];
  long cnt=0; int idx[16]; for(int i=0;i<n-1;i++) idx[i]=i+1; A[0]=0; int shown=0;
  while(1){
    for(int i=0;i<n-1;i++) A[i+1]=idx[i];
    if(valid()){ cnt++; if(getenv("PRINTALL")){ printf("SET"); for(int q=0;q<n;q++) printf(" %d",A[q]); printf("\n"); } if(!shown){ shown=1; printf("  example:"); for(int i=0;i<n;i++) printf(" (%d,%d,%d)",A[i]%m[0],(A[i]/m[0])%m[1],A[i]/(m[0]*m[1])); printf("\n"); } }
    int i=n-2; while(i>=0 && idx[i]==G-1-(n-2-i)) i--;
    if(i<0) break;
    idx[i]++; for(int j=i+1;j<n-1;j++) idx[j]=idx[j-1]+1;
  }
  printf("n=%d G=Z%d x Z%d x Z%d (order %d, 2^n-1=%d): valid n-sets with 0: %ld\n",n,m[0],m[1],m[2],G,(1<<n)-1,cnt);
}
