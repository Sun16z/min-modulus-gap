/* rh.c: for each one-AP (DU) prefix (lines "PRE w1 ... wr" on stdin), compute
   D = word length in Cay(Z/M, {±y} ∪ W0), H_{r+2}, RH = H_{r+2} ∩ (2σ − H_r),
   and which k ≥ 2 kills each RH position. Usage: ./rh M y [EXC=1 prints exceptions] */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define MAXM 16400
int main(int argc,char**argv){
  int M=atoi(argv[1]), y=atoi(argv[2]); int exc=getenv("EXC")!=NULL;
  static char line[4096]; int D[MAXM], q[MAXM];
  long tot=0, hzero=0, rhzero=0, legal=0; long hs[64]={0}, rs[64]={0}, kk[64]={0}, already=0;
  long p2c[8]={0}, p2h[8]={0};
  while(fgets(line,sizeof line,stdin)){
    if(strncmp(line,"PRE",3)) continue;
    int W[64], r=0; char*p=line+3; char*e;
    for(;;){ long v=strtol(p,&e,10); if(e==p) break; W[r++]=(int)v; p=e; }
    long s=0; for(int i=0;i<r;i++) s+=W[i]; int sg=(int)(s%M);
    int G[66], g=0; G[g++]=y%M; G[g++]=(M-y%M)%M; for(int i=0;i<r;i++) G[g++]=W[i];
    for(int i=0;i<M;i++) D[i]=99; D[0]=0; int h=0,t=0; q[t++]=0;
    while(h<t){ int u=q[h++]; if(D[u]>=r+3) continue; for(int j=0;j<g;j++){ int v=(u+G[j])%M; if(D[v]==99){D[v]=D[u]+1;q[t++]=v;} } }
    /* parallel pairs w, w+2y in W0 */
    int inW[MAXM]; memset(inW,0,sizeof(int)*M); for(int i=0;i<r;i++) inW[W[i]]=1;
    int p2=0; for(int i=0;i<r;i++) if(inW[(W[i]+2*y)%M]) p2++;
    tot++; if(p2>7)p2=7; p2c[p2]++;
    int nh=0, nr=0;
    for(int z=0;z<M;z++) if(D[z]>r+2){ nh++;
      int zz=((2*sg-z)%M+M)%M; if(D[zz]>r){ nr++;
        int x=((z-sg)%M+M)%M;
        if(x==0||x==y%M||x==(M-y%M)%M||inW[x]){ already++; continue; }
        int kill=0; for(int k=2;k<=r+1;k++){ int w=(int)(((sg-(long)k*x)%M+M)%M); if(D[w]<=r+1-k){kill=k;break;} }
        kk[kill]++; if(!kill) legal++;
      } }
    if(nh==0) hzero++; else p2h[p2]++; if(nr==0) rhzero++;
    hs[nh<63?nh:63]++; rs[nr<63?nr:63]++;
    if(exc && nh>0){ printf("EXC p2=%d |H|=%d |RH|=%d W0=",p2,nh,nr); for(int i=0;i<r;i++) printf(" %d",W[i]); printf(" H="); for(int z=0;z<M;z++) if(D[z]>r+2) printf(" %d",z); printf("\n"); }
  }
  printf("M=%d y=%d prefixes=%ld  H_{r+2}=empty: %ld  RH=empty: %ld  legal: %ld  x-in-C: %ld\n",M,y,tot,hzero,rhzero,legal,already);
  printf("|H| dist:"); for(int i=0;i<64;i++) if(hs[i]) printf(" %d:%ld",i,hs[i]); printf("\n");
  printf("|RH| dist:"); for(int i=0;i<64;i++) if(rs[i]) printf(" %d:%ld",i,rs[i]); printf("\n");
  printf("first killing k (0=none):"); for(int i=0;i<64;i++) if(kk[i]) printf(" k=%d:%ld",i,kk[i]); printf("\n");
  printf("p2 counts (all / with H nonempty):"); for(int i=0;i<8;i++) if(p2c[i]) printf(" p2=%d:%ld/%ld",i,p2c[i],p2h[i]); printf("\n");
  return 0; }
