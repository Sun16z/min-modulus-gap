/* sg.c: signed doubling graph u -> v iff v = 2u + 2e (e = +-1) on every one-AP (DU) prefix, y = 1.
   Checks Lemma SI (p2 = 0 => in-degree <= 1), Lemma SC (cycles: 2|sum e| >= l + 2), Lemma SP (every directed path
   w_0..w_{l-1}: D(-w_0 - 2S) >= l), and tabulates |E| and the longest path against the sign of sum_j m_j (p2 = 0).
   Usage: ./sg M < PRE-lines */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define UNSEEN 1000000
static int M,r,W[64],D[1<<15],q[1<<15],adj[16][16],sgn[16][16]; static long spbad=0,spn=0,scbad=0,scn=0; static int best;
static void dfs(int start,int u,int len,int S,int used){ /* path start..u with len vertices, sign sum S */
  if(len>best) best=len;
  if(len>=2){ long z=((-(long)W[start]-2L*S)%M+M)%M; spn++; if(D[z]<len) spbad++; }
  for(int v=0;v<r;v++) if(adj[u][v]){ if(v==start && len>=2){ scn++; int l=len; int SS=S+sgn[u][v]; if(2*abs(SS)<l+2) scbad++; }
    if(!(used>>v&1)) dfs(start,v,len+1,S+sgn[u][v],used|1<<v); } }
int main(int c,char**v){ M=atoi(v[1]); static char L[4096]; long tot=0,sibad=0; long tab[2][20][20]; memset(tab,0,sizeof tab);
  long lowE_neg=0;
  while(fgets(L,sizeof L,stdin)){ if(strncmp(L,"PRE",3)) continue; r=0; char*p=L+3,*e;
    for(;;){long x=strtol(p,&e,10); if(e==p)break; W[r++]=(int)x; p=e;}
    int pp=0; for(int i=0;i<r;i++) for(int j=0;j<r;j++) if((W[i]+2)%M==W[j]) pp++;
    int G[66],g=0; G[g++]=1; G[g++]=M-1; for(int i=0;i<r;i++) G[g++]=W[i];
    for(int i=0;i<M;i++) D[i]=UNSEEN; D[0]=0; int h=0,t=0; q[t++]=0;
    while(h<t){int u=q[h++]; for(int j=0;j<g;j++){int w=(u+G[j])%M; if(D[w]==UNSEEN){D[w]=D[u]+1;q[t++]=w;}}}
    int E=0; memset(adj,0,sizeof adj);
    for(int i=0;i<r;i++) for(int j=0;j<r;j++){ if(i==j) continue; for(int s=-1;s<=1;s+=2) if(((2L*W[i]+2*s)%M+M)%M==W[j]){ adj[i][j]=1; sgn[i][j]=s; E++; } }
    if(!pp) for(int j=0;j<r;j++){ int in=0; for(int i=0;i<r;i++) in+=adj[i][j]; if(in>1) sibad++; }
    best=1; for(int s=0;s<r;s++) dfs(s,s,1,0,1<<s);
    int P[80]={0}; for(int z=0;z<M;z++) P[D[z]<79?D[z]:79]++; for(int j=1;j<80;j++) P[j]+=P[j-1];
    long sm=0; for(int j=1;j<=r+1;j++) sm+=P[j]+P[r+2-j]-M;
    if(!pp){ tab[sm<=0][E][best]++; if(sm<=0 && E<r-1) lowE_neg++; }
    tot++; }
  printf("M=%d r=%d prefixes=%ld | SI violations (p2=0) %ld | SC cycles %ld violations %ld | SP paths %ld violations %ld\n",M,r,tot,sibad,scn,scbad,spn,spbad);
  for(int a=1;a>=0;a--){ printf(" p2=0, sum m_j %s 0: (|E|, longest path) counts:", a?"<=":">"); for(int E=0;E<20;E++) for(int b=0;b<20;b++) if(tab[a][E][b]) printf(" (%d,%d):%ld",E,b,tab[a][E][b]); printf("\n"); }
  printf(" p2=0 with sum<=0 and |E| < r-1: %ld\n",lowE_neg); return 0; }
