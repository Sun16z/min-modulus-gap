/* r16_ps3.c (r15_ps2.c plus the split Delta = Delta_repeat + Delta_trunc): checks ChatGPT's identities on every one-AP (DU) prefix, y = 1.
   PM: Σ_{j=1}^{L-1} m_j = (L+1)M − 2Σ d_L − 2,  L = r+2, m_j = |P_j| + |P_{L-j}| − M, d_L = min(D, L)
   PE: Σ m_j = 10q − 3 − E,  E = Σ_{z∉B} (d_L(z) + d_L(σ−z) − (r+2))
   GS2: 2 Σ D0 = rM + Ξ,  D0 = subset + ±1 distance,  Ξ = Σ_i (g_i η_i − ⌈η_i²/2⌉), η_i = g_i − |h_{i+1} − h_i|
   PS: Σ m_j = 3M − 2 − Ξ + 2Δ,  Δ = Σ (D0 − d_L)
   and cross-classifies (max_j m_j > 0 ?) × (Σ m_j > 0 ?).  Usage: ./ps M < PRE-lines */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define UNSEEN 1000000
#define MX 1100
int main(int c,char**v){ int M=atoi(v[1]); int dump=getenv("DUMP")!=NULL; static char L[4096]; static int D[MX],q[MX],D0[MX],inB[MX];
  long ntr=0,ntrp0=0,bigtr=0; double xs=0,xmn=1e9,xmx=0,ds=0,dmn=1e9,dmx=0; long np0=0; long tot=0, bad[4]={0}, cls[2][2]={{0}}, clsp0[2][2]={{0}}; long sumhist[3000]={0};
  while(fgets(L,sizeof L,stdin)){ if(strncmp(L,"PRE",3)) continue; int W[64],r=0; char*p=L+3,*e;
    for(;;){long x=strtol(p,&e,10); if(e==p)break; W[r++]=(int)x; p=e;}
    long s=0; for(int i=0;i<r;i++) s+=W[i]; int sg=(int)(s%M); int Lr=r+2; int nb=1<<r;
    int G[66],g=0; G[g++]=1; G[g++]=M-1; for(int i=0;i<r;i++) G[g++]=W[i];
    for(int i=0;i<M;i++) D[i]=UNSEEN; D[0]=0; int h=0,t=0; q[t++]=0;
    while(h<t){int u=q[h++]; for(int j=0;j<g;j++){int w=(u+G[j])%M; if(D[w]==UNSEEN){D[w]=D[u]+1;q[t++]=w;}}}
    /* D0 by brute force over subsets (cyclic distance) */
    static int bs[1<<12], bh[1<<12], idx[1<<12];
    for(int z=0;z<M;z++){ D0[z]=UNSEEN; inB[z]=0; }
    for(int U=0;U<nb;U++){ long ss=0; int hh=0; for(int i=0;i<r;i++) if(U>>i&1){ss+=W[i];hh++;} bs[U]=(int)(ss%M); bh[U]=hh; inB[bs[U]]=1; }
    for(int z=0;z<M;z++) for(int U=0;U<nb;U++){ int d=(z-bs[U]+M)%M; if(M-d<d) d=M-d; if(bh[U]+d<D0[z]) D0[z]=bh[U]+d; }
    /* Ξ */
    for(int U=0;U<nb;U++) idx[U]=U;
    for(int a=1;a<nb;a++){int vv=idx[a],j=a-1; while(j>=0 && bs[idx[j]]>bs[vv]){idx[j+1]=idx[j];j--;} idx[j+1]=vv;}
    long Xi=0; for(int a=0;a<nb;a++){ int i1=idx[a], i2=idx[(a+1)%nb]; int gp=(bs[i2]-bs[i1]+M)%M; int dh=bh[i2]-bh[i1]; if(dh<0)dh=-dh; int eta=gp-dh; if(eta<2) bad[3]++; Xi+= (long)gp*eta - (eta*eta+1)/2; }
    long Drep=0,Dtr=0; long sumd=0, sumD0=0, E=0, Del=0; for(int z=0;z<M;z++){ int dl=D[z]<Lr?D[z]:Lr; sumd+=dl; sumD0+=D0[z]; Del+=D0[z]-dl; Drep+=D0[z]-D[z]; if(D[z]>Lr) Dtr+=D[z]-Lr;
      if(!inB[z]){ int z2=((sg-z)%M+M)%M; int dl2=D[z2]<Lr?D[z2]:Lr; E+=dl+dl2-(r+2); } }
    int P[64]={0}; for(int z=0;z<M;z++){ int d=D[z]<63?D[z]:63; P[d]++; } for(int j=1;j<64;j++) P[j]+=P[j-1];
    long sm=0; int mx=-(1<<30); for(int j=1;j<=Lr-1;j++){ int m=P[j]+P[Lr-j]-M; sm+=m; if(m>mx) mx=m; }
    long Q=1L<<r;
    if(sm != (long)(Lr+1)*M-2*sumd-2) bad[0]++;
    if(sm != 10*Q-3-E) bad[1]++;
    if(2*sumD0 != (long)r*M+Xi) bad[2]++;
    if(sm != 3L*M-2-Xi+2*Del) bad[3]++;
    int a=mx>0, b=sm>0; cls[a][b]++;
    int pp=0; { static char mm[MX]; memset(mm,0,M); for(int i=0;i<r;i++) mm[W[i]]=1; for(int i=0;i<r;i++) if(mm[(W[i]+2)%M]) pp++; }
    if(Dtr>0) ntr++; if(Dtr>bigtr) bigtr=Dtr; if(Drep+Dtr!=Del) bad[3]+=1000000; if(!pp){ if(Dtr>0) ntrp0++; clsp0[a][b]++; double xr=(double)Xi/M, dr=2.0*Del/M; np0++; xs+=xr; ds+=dr; if(xr<xmn)xmn=xr; if(xr>xmx)xmx=xr; if(dr<dmn)dmn=dr; if(dr>dmx)dmx=dr; }
    if(dump && a && !b && !pp) printf("MAXPOS_SUMNEG sum=%ld max=%d W0=%s",sm,mx,L+3);
    tot++; }
  printf("M=%d prefixes=%ld identity failures PM/PE/GS2/PS(+eta<2): %ld %ld %ld %ld\n",M,tot,bad[0],bad[1],bad[2],bad[3]);
  printf(" all:  max>0&sum>0 %ld | max>0&sum<=0 %ld | max<=0&sum>0 %ld | max<=0&sum<=0 %ld\n",cls[1][1],cls[1][0],cls[0][1],cls[0][0]);
  printf(" p2=0: max>0&sum>0 %ld | max>0&sum<=0 %ld | max<=0&sum>0 %ld | max<=0&sum<=0 %ld\n",clsp0[1][1],clsp0[1][0],clsp0[0][1],clsp0[0][0]);
  printf(" p2=0: Xi/M min %.3f mean %.3f max %.3f | 2Delta/M min %.3f mean %.3f max %.3f\n",xmn,xs/np0,xmx,dmn,ds/np0,dmx);
  printf(" prefixes with Delta_trunc>0: %ld (p2=0: %ld), max Delta_trunc %ld\n",ntr,ntrp0,bigtr);
  return 0; }
