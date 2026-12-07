/* coll.c: compare |P_j| with N_j = number of reduced words of length <= j
   (multisets of W0 of size a, times net ±y count t with |t| <= j - a): N_j = Σ_a C(r+a-1,a)(2(j-a)+1).
   Deficit N_j − |P_j| counts the collisions forced among short sums. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define UNSEEN 1000000
static long binom(int n,int k){ if(k<0||k>n) return 0; long r=1; for(int i=1;i<=k;i++) r=r*(n-k+i)/i; return r; }
int main(int c,char**v){int M=atoi(v[1]),y=atoi(v[2]);static char L[4096];static int D[1100],q[1100];
 long tot=0; static long def[8][4000]; int R=0;
 while(fgets(L,sizeof L,stdin)){ if(strncmp(L,"PRE",3))continue; int W[64],r=0;char*p=L+3,*e;
  for(;;){long x=strtol(p,&e,10);if(e==p)break;W[r++]=x;p=e;} R=r;
  int G[66],g=0;G[g++]=y;G[g++]=M-y;for(int i=0;i<r;i++)G[g++]=W[i];
  for(int i=0;i<M;i++)D[i]=UNSEEN;D[0]=0;int h=0,t=0;q[t++]=0;
  while(h<t){int u=q[h++];for(int j=0;j<g;j++){int w=(u+G[j])%M;if(D[w]==UNSEEN){D[w]=D[u]+1;q[t++]=w;}}}
  int P[40]={0}; for(int z=0;z<M;z++) for(int j=(D[z]<40?D[z]:40);j<40;j++) P[j]++;
  for(int j=1;j<=5;j++){ long N=0; for(int a=0;a<=j;a++) N+=binom(r+a-1,a)*(2*(j-a)+1); long d=N-P[j]; if(d>3999)d=3999; if(d<0)d=0; def[j][d]++; }
  tot++; }
 for(int j=1;j<=5;j++){ long N=0; for(int a=0;a<=j;a++) N+=binom(R+a-1,a)*(2*(j-a)+1);
  long mn=-1,mx=0,sum=0; for(int d=0;d<4000;d++) if(def[j][d]){ if(mn<0)mn=d; mx=d; sum+=d*def[j][d]; }
  printf("M=%d r=%d j=%d N_j=%ld (M=%d): deficit N_j-|P_j| min %ld mean %.1f max %ld\n",M,R,j,N,M,mn,(double)sum/tot,mx); } }
