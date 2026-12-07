/* r18_m1.c: distribution of m_1 = |P_1| + |P_{r+1}| - M = r + 3 - |H_{r+1}| on every one-AP (DU) prefix (y = 1); also the best single j.
   Usage: ./m1 M < PRE-lines */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define UNSEEN 1000000
int main(int c,char**v){ int M=atoi(v[1]); static char L[4096]; static int D[1<<14],q[1<<14]; long hh[300]={0},hh1[300]={0}; long tot=0,m1neg=0,m1neg0=0,n0=0; long bestj[40]={0}, bestj0[40]={0};
  while(fgets(L,sizeof L,stdin)){ if(strncmp(L,"PRE",3)) continue; int W[64],r=0; char*p=L+3,*e;
    for(;;){long x=strtol(p,&e,10); if(e==p)break; W[r++]=(int)x; p=e;}
    int pp=0; for(int i=0;i<r;i++) for(int j=0;j<r;j++) if((W[i]+2)%M==W[j]) pp++;
    int G[66],g=0; G[g++]=1; G[g++]=M-1; for(int i=0;i<r;i++) G[g++]=W[i];
    for(int i=0;i<M;i++) D[i]=UNSEEN; D[0]=0; int h=0,t=0; q[t++]=0;
    while(h<t){int u=q[h++]; for(int j=0;j<g;j++){int w=(u+G[j])%M; if(D[w]==UNSEEN){D[w]=D[u]+1;q[t++]=w;}}}
    int P[80]={0}; for(int z=0;z<M;z++) P[D[z]<79?D[z]:79]++; for(int j=1;j<80;j++) P[j]+=P[j-1];
    int m1=P[1]+P[r+1]-M; int first=0; for(int j=1;j<=r+1;j++) if(P[j]+P[r+2-j]-M>0){ first=j; break; }
    if(m1<=0){ m1neg++; if(!pp){ m1neg0++; if(m1neg0<=12) printf("  p2=0 m1=%d W=%s",m1,L+3);} }
    if(!pp){ n0++; hh[M-P[r+1]<299?M-P[r+1]:299]++; } else hh1[M-P[r+1]<299?M-P[r+1]:299]++; bestj[first]++; if(!pp) bestj0[first]++; tot++; }
  printf("M=%d prefixes=%ld m1<=0: %ld (p2=0: %ld of %ld) | smallest working j (0 = none):",M,tot,m1neg,m1neg0,n0);
  for(int j=0;j<40;j++) if(bestj[j]) printf(" j=%d:%ld",j,bestj[j]); printf(" | p2=0:"); for(int j=0;j<40;j++) if(bestj0[j]) printf(" j=%d:%ld",j,bestj0[j]); printf("\n |H_{r+1}| p2=0:"); for(int k=0;k<300;k++) if(hh[k]) printf(" %d:%ld",k,hh[k]); printf("\n |H_{r+1}| p2>=1:"); for(int k=0;k<300;k++) if(hh1[k]) printf(" %d:%ld",k,hh1[k]); printf("\n"); return 0; }
