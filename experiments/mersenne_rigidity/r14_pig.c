/* pig.c: pigeonhole filter. For j+k = r+2, |P_j| + |P_k| > M forces P_{r+2} = Z/M.
   Reports which j gives the largest |P_j| + |P_{r+2-j}| − M, and lists the prefixes where no j works (DUMP=1). */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define UNSEEN 1000000
int main(int c,char**v){int M=atoi(v[1]),y=atoi(v[2]);int dump=getenv("DUMP")!=NULL;static char L[4096];static int D[1100],q[1100];
 long tot=0,best[40]={0},fail=0; int R=0;
 while(fgets(L,sizeof L,stdin)){ if(strncmp(L,"PRE",3))continue; int W[64],r=0;char*p=L+3,*e;
  for(;;){long x=strtol(p,&e,10);if(e==p)break;W[r++]=x;p=e;} R=r;
  int G[66],g=0;G[g++]=y;G[g++]=M-y;for(int i=0;i<r;i++)G[g++]=W[i];
  for(int i=0;i<M;i++)D[i]=UNSEEN;D[0]=0;int h=0,t=0;q[t++]=0;
  while(h<t){int u=q[h++];for(int j=0;j<g;j++){int w=(u+G[j])%M;if(D[w]==UNSEEN){D[w]=D[u]+1;q[t++]=w;}}}
  int P[40]={0}; for(int z=0;z<M;z++) for(int j=(D[z]<40?D[z]:40);j<40;j++) P[j]++;
  int bj=-1,bv=-(1<<30); for(int j=1;j<=r+1;j++){ int v=P[j]+P[r+2-j]-M; if(v>bv){bv=v;bj=j;} }
  if(bv>0) best[bj]++; else { fail++; if(dump){ int nh=M-P[r+2]; printf("NOPIG holes=%d W0=%s",nh,L+3);} }
  tot++; }
 printf("M=%d r=%d prefixes=%ld pigeonhole succeeds: %ld, fails: %ld; best j:",M,R,tot,tot-fail,fail); for(int j=0;j<40;j++) if(best[j]) printf(" %d:%ld",j,best[j]); printf("\n"); }
