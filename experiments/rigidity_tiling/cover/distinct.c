// For given s and modulus M: over valid s-subsets A of Z/M with 0 in A,
// compute D(A) = max over t of #distinct subset sums of A+t.
// Question: is D(A) >= 2^s - 1 for every valid A (s >= 5, M odd)?
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static int s, M, A[16], sums[1<<12], sz[1<<12];
static int valid(void){
  static unsigned char w[16][4096];
  for(int c=0;c<=s;c++) memset(w[c],0,M); w[0][0]=1;
  for(int i=0;i<s;i++) for(int c=1;c<=s;c++) for(int r=0;r<M;r++){
    int v=w[c][r]+w[c-1][(r-A[i]+M)%M]; w[c][r]= v>2?2:v; }
  int T=0; for(int i=0;i<s;i++) T=(T+A[i])%M;
  return w[s][T]==1;
}
int main(int argc,char**argv){
  s=atoi(argv[1]); M=atoi(argv[2]); int N=1<<s;
  long nVal=0, hist[1<<12]; memset(hist,0,sizeof hist); int minD=1<<30, shown=0;
  int idx[16]; for(int i=0;i<s-1;i++) idx[i]=i+1; A[0]=0;
  static unsigned short seen[16][4096]; unsigned short stamp=0;
  while(1){
    for(int i=0;i<s-1;i++) A[i+1]=idx[i];
    sums[0]=0; sz[0]=0;
    for(int m=1;m<N;m++){ int b=__builtin_ctz(m); sums[m]=(sums[m&(m-1)]+A[b])%M; sz[m]=sz[m&(m-1)]+1; }
    int ld=1; stamp++; if(!stamp){ memset(seen,0,sizeof seen); stamp=1; }
    for(int m=0;m<N&&ld;m++){ if(seen[sz[m]][sums[m]]==stamp) ld=0; seen[sz[m]][sums[m]]=stamp; }
    if(ld && valid()){
      nVal++;
      int best=0; static unsigned int hit[4096]; static unsigned int hs=0;
      for(int t=0;t<M;t++){ hs++; int c=0;
        for(int m=0;m<N;m++){ int r=(sums[m]+sz[m]*t)%M; if(hit[r]!=hs){hit[r]=hs;c++;} }
        if(c>best) best=c; }
      hist[best]++; if(best<minD) minD=best;
      if(best<N-1 && shown<5){ shown++; printf("  valid, D=%d:",best); for(int i=0;i<s;i++)printf(" %d",A[i]); printf("\n"); }
    }
    int i=s-2; while(i>=0 && idx[i]==M-1-(s-2-i)) i--;
    if(i<0) break;
    idx[i]++; for(int j=i+1;j<s-1;j++) idx[j]=idx[j-1]+1;
  }
  printf("s=%d M=%d valid(0 in A)=%ld minD=%d  D-hist:",s,M,nVal,nVal?minD:-1);
  for(int d=0;d<=N;d++) if(hist[d]) printf(" %d:%ld",d,hist[d]); printf("\n"); fflush(stdout);
}
