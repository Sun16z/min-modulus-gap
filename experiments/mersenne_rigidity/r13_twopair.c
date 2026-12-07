/* twopair.c: for each one-AP (DU) prefix ("PRE w1..wr" lines), with generators {±y} ∪ W0:
   D   = full word length (BFS);
   D_d = least length using a subset of W0, at most d duplicated pairs 2w, and ±y   (ChatGPT round 12, Lemma DP/HK);
   K_d = {z : D_d(z) > r+2}, H = {z : D(z) > r+2}.
   Also checks Lemma CG (exact hole count of subset intervals, L = r and r+2), the GB2 bound T_2 <= (3/8) 2^r when p2 = 0,
   and the RH-D midpoint conjecture.  Usage: ./twopair M y  < PRE-lines */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define BIG 1000000
#define MX 1100
int M,y;
static int cmpi(const void*a,const void*b){return *(int*)a-*(int*)b;}
int main(int argc,char**argv){ M=atoi(argv[1]); y=atoi(argv[2]); int dump=getenv("DUMP")!=NULL;
  static char L[4096]; static int D[MX],q[MX],ys[MX],D0[MX],D1[MX],D2[MX],D3[MX],inW[MX];
  for(int i=0;i<M;i++) ys[i]=BIG; for(int t=-(M);t<=M;t++){ int v=(int)((((long)t*y)%M+M)%M); int a=t<0?-t:t; if(a<ys[v]) ys[v]=a; }
  long tot=0; long cnt[2][6]={{0}}; /* [p2][stat] */ long hk[2][5][4]; memset(hk,0,sizeof hk);
  long cgbad=0, gbbad=0; double gbmax=0; long rhtot=0, rhmid=0, hc2tot=0, hc2fail=0;
  long tpfail0=0, tpfail1=0;
  while(fgets(L,sizeof L,stdin)){ if(strncmp(L,"PRE",3)) continue; int W[64],r=0; char*p=L+3,*e;
    for(;;){long v=strtol(p,&e,10); if(e==p)break; W[r++]=(int)v; p=e;}
    long s=0; for(int i=0;i<r;i++) s+=W[i]; int sg=(int)(s%M); int Lr=r+2;
    /* full BFS */
    int G[66],g=0; G[g++]=y%M; G[g++]=(M-y%M)%M; for(int i=0;i<r;i++) G[g++]=W[i];
    for(int i=0;i<M;i++) D[i]=BIG; D[0]=0; int h=0,t=0; q[t++]=0;
    while(h<t){int u=q[h++]; for(int j=0;j<g;j++){int v=(u+G[j])%M; if(D[v]==BIG){D[v]=D[u]+1;q[t++]=v;}}}
    memset(inW,0,sizeof(int)*M); for(int i=0;i<r;i++) inW[W[i]]=1;
    int p2=0; for(int i=0;i<r;i++) if(inW[(W[i]+2*y)%M]) p2++; int pc=p2?1:0;
    /* D0: subsets + ±y */
    int nb=1<<r; static int bs[1<<12], bh[1<<12];
    for(int i=0;i<M;i++) D0[i]=BIG;
    for(int U=0;U<nb;U++){ long ss=0; int hh=0; for(int i=0;i<r;i++) if(U>>i&1){ss+=W[i];hh++;} bs[U]=(int)(ss%M); bh[U]=hh;
      for(int z=0;z<M;z++){ int st=ys[((z-bs[U])%M+M)%M]; if(st<BIG && hh+st<D0[z]) D0[z]=hh+st; } }
    /* D_d recursion */
    int *Dp[4]={D0,D1,D2,D3};
    for(int d=1;d<4;d++){ for(int z=0;z<M;z++){ int b=Dp[d-1][z]; for(int i=0;i<r;i++){ int v=Dp[d-1][((z-2*W[i])%M+2*M)%M]; if(v<BIG && v+2<b) b=v+2; } Dp[d][z]=b; } }
    int nH=0, nK[4]={0}; for(int z=0;z<M;z++){ if(D[z]>Lr) nH++; for(int d=0;d<4;d++) if(Dp[d][z]>Lr) nK[d]++; }
    tot++; cnt[pc][0]++; if(nH) cnt[pc][1]++;
    for(int d=0;d<4;d++){ if(nK[d]==nH) hk[pc][d][0]++; hk[pc][d][1]+=nK[d]; }
    if(nK[2]!=nH){ if(pc) tpfail1++; else { tpfail0++; if(dump){printf("TPFAIL p2=0 K2=%d H=%d W0=",nK[2],nH); for(int i=0;i<r;i++)printf(" %d",W[i]); printf("\n");} } }
    /* Lemma CG check (y=1 only: subset intervals are integer intervals) */
    if(y==1){ int idx[1<<12]; for(int U=0;U<nb;U++) idx[U]=U;
      /* sort by bs */
      for(int a=1;a<nb;a++){int v=idx[a],j=a-1; while(j>=0 && bs[idx[j]]>bs[v]){idx[j+1]=idx[j];j--;} idx[j+1]=v;}
      for(int LL=r; LL<=r+2; LL+=2){ long f=0; for(int a=0;a<nb;a++){ int i1=idx[a], i2=idx[(a+1)%nb]; int gap=bs[i2]-bs[i1]; if(a==nb-1) gap+=M;
          long v=gap-2L*LL+bh[i1]+bh[i2]-1; if(v>0) f+=v; }
        int direct=0; for(int z=0;z<M;z++) if(D0[z]>LL) direct++;
        if(direct!=f) cgbad++;
        if(LL==r && nH>0 && p2==0){ hc2tot++; long need=r+2+(long)(r+3)*(r+2)/2; if(f<need) hc2fail++; } }
      if(p2==0){ int T2=0; for(int U=0;U<nb;U++){ int v=(bs[U]+2)%M; for(int V=0;V<nb;V++) if(bs[V]==v){T2++;break;} }
        double ratio=(double)T2/nb; if(ratio>gbmax) gbmax=ratio; if(8*T2>3*nb) gbbad++; } }
    /* RH-D midpoint */
    for(int z=0;z<M;z++) if(D[z]>Lr && D[((2*sg-z)%M+M)%M]>r){ rhtot++; int x=((z-sg)%M+M)%M; int ok=0;
      int A[65],na=0; A[na++]=0; for(int i=0;i<r;i++) A[na++]=W[i];
      for(int a=0;a<na && !ok;a++) for(int b=a+1;b<na;b++) if((A[a]+A[b])%M==(2*x)%M){ok=1;break;}
      rhmid+=ok; if(dump) { printf("RH ok=%d x=%d W0=",ok,x); for(int i=0;i<r;i++)printf(" %d",W[i]); printf("\n"); } }
  }
  printf("M=%d y=%d prefixes=%ld\n",M,y,tot);
  for(int pc=0;pc<2;pc++){ printf(" p2%s: prefixes %ld, with H_{r+2} nonempty %ld\n", pc?">=1":"=0", cnt[pc][0], cnt[pc][1]);
    for(int d=0;d<4;d++) printf("   d=%d: K_d = H in %ld prefixes; total |K_d| = %ld\n", d, hk[pc][d][0], hk[pc][d][1]); }
  printf(" Two-Pair Cover (K_2 = H) failures: p2=0: %ld, p2>=1: %ld\n", tpfail0, tpfail1);
  if(y==1) printf(" Lemma CG mismatches: %ld; GB2 violations (p2=0): %ld, max T2/2^r = %.4f; HC2 on holed p2=0 prefixes: %ld checked, %ld fail\n", cgbad, gbbad, gbmax, hc2tot, hc2fail);
  printf(" RH points: %ld, midpoint of two points of {0} ∪ W0: %ld\n", rhtot, rhmid);
  return 0; }
