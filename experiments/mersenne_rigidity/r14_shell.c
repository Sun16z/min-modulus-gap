/* shell.c (round 13 follow-up): outer-shell statistics of one-AP (DU) prefixes.
   For each prefix: D = word length in Cay(Z/M,{±y}∪W0); Δ2 = |H_r| − |P_2|, Δ3 = |H_{r−1}| − |P_3|.
   Histograms over all prefixes, over prefixes with H_{r+2} ≠ ∅, and over prefixes with RH ≠ ∅.
   For each RH point: the MD test (D(2x) ≤ 2, D(σ−2x) ≤ r−1) and the BS3 union sizes for k = 1, 2.
   Usage: ./shell M y < PRE-lines */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define UNSEEN 1000000
#define MX 1100
int main(int argc,char**argv){ int M=atoi(argv[1]), y=atoi(argv[2]); int dump=getenv("DUMP")!=NULL;
  static char L[4096]; static int D[MX],q[MX],mark[MX];
  #define OFF 64
  static long h2[3][160], h3[3][160]; long tot=0, md[2][2]={{0}}, rhp=0; long bs1slack[64]={0}, bs2slack[64]={0}; static long capall[400], caphol[400]; long feas=0, feasHol=0;
  while(fgets(L,sizeof L,stdin)){ if(strncmp(L,"PRE",3)) continue; int W[64],r=0; char*p=L+3,*e;
    for(;;){long v=strtol(p,&e,10); if(e==p)break; W[r++]=(int)v; p=e;}
    long s=0; for(int i=0;i<r;i++) s+=W[i]; int sg=(int)(s%M);
    int G[66],g=0; G[g++]=y%M; G[g++]=(M-y%M)%M; for(int i=0;i<r;i++) G[g++]=W[i];
    for(int i=0;i<M;i++) D[i]=UNSEEN; D[0]=0; int h=0,t=0; q[t++]=0;
    while(h<t){int u=q[h++]; for(int j=0;j<g;j++){int v=(u+G[j])%M; if(D[v]==UNSEEN){D[v]=D[u]+1;q[t++]=v;}}}
    int P2=0,P3=0,Hr=0,Hr1=0,nH=0; for(int z=0;z<M;z++){ if(D[z]<=2)P2++; if(D[z]<=3)P3++; if(D[z]>r)Hr++; if(D[z]>r-1)Hr1++; if(D[z]>r+2)nH++; }
    int nRH=0; for(int z=0;z<M;z++) if(D[z]>r+2 && D[((2*sg-z)%M+M)%M]>r) nRH++;
    int d2=Hr-P2+OFF, d3=Hr1-P3+OFF; if(d2<0)d2=0; if(d2>159)d2=159; if(d3<0)d3=0; if(d3>159)d3=159;
    h2[0][d2]++; h3[0][d3]++; if(nH){h2[1][d2]++; h3[1][d3]++;} if(nRH){h2[2][d2]++; h3[2][d3]++;}
    tot++;
    { /* capacity filter HCj: a hole z gives z − P_j ⊆ H_{r+2−j}; so min_j (|H_{r+2−j}| − |P_j|) < 0 forces H_{r+2} = ∅ */
      int best=1<<30; for(int j=1;j<=r+1;j++){ int Pj=0,Hj=0; for(int z=0;z<M;z++){ if(D[z]<=j)Pj++; if(D[z]>r+2-j)Hj++; } if(Hj-Pj<best) best=Hj-Pj; }
      int bi=best+200; if(bi<0)bi=0; if(bi>399)bi=399; capall[bi]++; if(nH) caphol[bi]++; if(best>=0){ feas++; if(nH) feasHol++; } }
    for(int zp=0;zp<M;zp++){ int zm=((2*sg-zp)%M+M)%M; if(!(D[zp]>r+2 && D[zm]>r)) continue; rhp++;
      int x=((zp-sg)%M+M)%M; int a=D[(2*x)%M]<=2, b=D[((sg-2*x)%M+M)%M]<=r-1; md[a][b]++;
      for(int k=1;k<=2;k++){ memset(mark,0,sizeof(int)*M); int cnt=0;
        for(int u=0;u<M;u++){ if(D[u]<=k && D[((sg-u)%M+M)%M]>r+1-k) mark[((sg-u)%M+M)%M]=1;      /* A_k */
          if(D[u]<=k+1) mark[((zp-u)%M+M)%M]=1;                                                 /* z+ − P_{k+1} */
          if(D[u]<=k-1) mark[((zm-u)%M+M)%M]=1; }                                               /* z− − P_{k−1} */
        int bad=0; for(int u=0;u<M;u++) if(mark[u]){ cnt++; if(D[u]<=r+1-k) bad++; }
        int Hk=0; for(int u=0;u<M;u++) if(D[u]>r+1-k) Hk++;
        if(bad) printf("BS3 VIOLATION k=%d\n",k);
        int sl=Hk-cnt; if(sl>63)sl=63; if(k==1) bs1slack[sl]++; else bs2slack[sl]++;
        if(dump) printf("RH x=%d k=%d |BS3 union|=%d |H_{r+1-k}|=%d MD=(%d,%d) W0=%s",x,k,cnt,Hk,a,b,L+3); } }
  }
  const char*nm[3]={"all","H_{r+2}!=0","RH!=0"};
  printf("M=%d y=%d prefixes=%ld\n",M,y,tot);
  for(int c=0;c<3;c++){ printf(" Δ2=|H_r|-|P_2| (%s):",nm[c]); for(int i=0;i<160;i++) if(h2[c][i]) printf(" %d:%ld",i-OFF,h2[c][i]); printf("\n"); }
  for(int c=0;c<3;c++){ printf(" Δ3=|H_{r-1}|-|P_3| (%s):",nm[c]); for(int i=0;i<160;i++) if(h3[c][i]) printf(" %d:%ld",i-OFF,h3[c][i]); printf("\n"); }
  printf(" RH points %ld; MD table [D(2x)<=2][x in F2]: (1,1)=%ld (1,0)=%ld (0,1)=%ld (0,0)=%ld\n",rhp,md[1][1],md[1][0],md[0][1],md[0][0]);
  printf(" BS3 slack |H_{r+1-k}| - |union|, k=1:"); for(int i=0;i<64;i++) if(bs1slack[i]) printf(" %d:%ld",i,bs1slack[i]);
  printf("; k=2:"); for(int i=0;i<64;i++) if(bs2slack[i]) printf(" %d:%ld",i,bs2slack[i]); printf("\n");
  printf(" capacity filter: prefixes with min_j(|H_{r+2-j}|-|P_j|) >= 0: %ld (of which %ld really have a hole)\n",feas,feasHol);
  printf(" min_j slack (all):"); for(int i=0;i<400;i++) if(capall[i]) printf(" %d:%ld",i-200,capall[i]); printf("\n");
  printf(" min_j slack (holed):"); for(int i=0;i<400;i++) if(caphol[i]) printf(" %d:%ld",i-200,caphol[i]); printf("\n");
  return 0; }
