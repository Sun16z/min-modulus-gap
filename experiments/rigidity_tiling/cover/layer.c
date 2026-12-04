// For M = 2^s - 1: among s-subsets A of Z/M with 0 in A, classify
//  LD   = "layer-distinct": subsets of equal size have distinct sums (implied by validity)
//  COV  = some translate A+t has subset sums covering all of Z/M
//  VAL  = valid (no other size-s multiset of elements of A has sum = sum A)
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static int s, M;
static int A[16];
static int sums[1<<12], sz[1<<12];
static int valid(void){
  // ways[c][r] capped at 2
  static unsigned char w[16][1024];
  memset(w,0,sizeof w); w[0][0]=1;
  for(int i=0;i<s;i++) for(int c=1;c<=s;c++) for(int r=0;r<M;r++){
    int v=w[c][r]+w[c-1][(r-A[i]+M)%M]; w[c][r]= v>2?2:v; }
  int T=0; for(int i=0;i<s;i++) T=(T+A[i])%M;
  return w[s][T]==1;
}
int main(int argc,char**argv){
  s=atoi(argv[1]); M=(1<<s)-1; int N=1<<s;
  long nLD=0,nLDcov=0,nVal=0,nValcov=0,shown=0;
  int idx[16]; for(int i=0;i<s-1;i++) idx[i]=i+1;
  A[0]=0;
  while(1){
    for(int i=0;i<s-1;i++) A[i+1]=idx[i];
    // subset sums
    sums[0]=0; sz[0]=0;
    for(int m=1;m<N;m++){ int b=__builtin_ctz(m); sums[m]=(sums[m&(m-1)]+A[b])%M; sz[m]=sz[m&(m-1)]+1; }
    // layer distinct
    int ld=1;
    static unsigned char seen[16][1024];
    for(int k=0;k<=s;k++) memset(seen[k],0,M);
    for(int m=0;m<N&&ld;m++){ if(seen[sz[m]][sums[m]]) ld=0; seen[sz[m]][sums[m]]=1; }
    if(ld){
      nLD++;
      int cov=0;
      static unsigned char hit[1024];
      for(int t=0;t<M&&!cov;t++){
        memset(hit,0,M); int c=0;
        for(int m=0;m<N;m++){ int r=(sums[m]+sz[m]*t)%M; if(!hit[r]){hit[r]=1;c++;} }
        if(c==M) cov=1;
      }
      int v=valid();
      if(cov) nLDcov++;
      if(v){ nVal++; if(cov) nValcov++; }
      if(!cov && shown<8){ shown++; printf("LD, no covering translate%s:",v?" (VALID)":""); for(int i=0;i<s;i++)printf(" %d",A[i]); printf("\n"); }
    }
    int i=s-2; while(i>=0 && idx[i]==M-1-(s-2-i)) i--;
    if(i<0) break;
    idx[i]++; for(int j=i+1;j<s-1;j++) idx[j]=idx[j-1]+1;
  }
  printf("s=%d M=%d: layer-distinct %ld (with covering translate %ld); valid %ld (covering %ld)\n",s,M,nLD,nLDcov,nVal,nValcov);
}
