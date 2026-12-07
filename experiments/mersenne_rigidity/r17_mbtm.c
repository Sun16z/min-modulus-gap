/* mbtm.c: checks ChatGPT's Lemma MBTM on every prefix read: W (residues mod m = 2^k - 1) -> W u {m - 1} mod M_k = 2m + 1.
   J^mod_k = (k+1) M_k - 2 sum D_k - 2;  claim J^mod_k >= 2 J^mod_{k-1} + k - 1 - 2 sum_z e(t_z),
   e(t) = |t| + 2[|t| = 1], t_z = wrap count of the BFS shortest representation of z (integer sum z + t_z m).  Usage: ./mbtm m k < PRE-lines */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define UNSEEN 1000000
static int D[1<<15],q[1<<15]; static long I[1<<15];
static long bfs(int M,int*G,int g,int track){ for(int i=0;i<M;i++)D[i]=UNSEEN; D[0]=0; I[0]=0; int h=0,t=0; q[t++]=0; long s=0;
  while(h<t){int u=q[h++]; s+=D[u]; for(int j=0;j<g;j++){int v=((u+G[j])%M+M)%M; if(D[v]==UNSEEN){D[v]=D[u]+1; if(track) I[v]=I[u]+G[j]; q[t++]=v;}}} return s; }
int main(int c,char**v){ int m=atoi(v[1]),k=atoi(v[2]),Mk=2*m+1; static char L[4096]; long tot=0,bad=0,eq=0; double slack=0; long minslack=1L<<40;
  while(fgets(L,sizeof L,stdin)){ if(strncmp(L,"PRE",3)) continue; int W[64],r=0; char*p=L+3,*e;
    for(;;){long x=strtol(p,&e,10); if(e==p)break; W[r++]=(int)x; p=e;}
    int G[70],g=0; G[g++]=1; G[g++]=-1; for(int i=0;i<r;i++) G[g++]=W[i];
    long S0=bfs(m,G,g,1); long Se=0; for(int z=0;z<m;z++){ long d=I[z]-z; long t=d/m; if(d%m) { printf("bad wrap\n"); return 1; } long a=t<0?-t:t; Se+=a+(a==1?2:0); }
    long J0=(long)k*m-2*S0-2;
    G[g++]=m-1; long S1=bfs(Mk,G,g,0); long J1=(long)(k+1)*Mk-2*S1-2;
    long rhs=2*J0+k-1-2*Se; if(J1<rhs) bad++; if(J1==rhs) eq++; if(J1-rhs<minslack) minslack=J1-rhs; slack+=J1-rhs; tot++; }
  printf("m=%d k=%d sets=%ld MBTM violations=%ld equalities=%ld min slack=%ld mean slack=%.1f\n",m,k,tot,bad,eq,minslack,slack/tot);
  return 0; }
