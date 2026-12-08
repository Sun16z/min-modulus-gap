/* r20_ac.c: round-19 checks on every one-AP (DU) prefix with y = 1 and p2 = 0.   Usage: ./r20_ac M < PRE-lines
   A = P_1 = {0, +-1} u W, s = |A| = r + 3.
   * Lemma AC: for every t with -t not in A,  d_t = s - 2 b_t + lambda_t - q_t + 2 I_t,  and q_t <= 1, where
       K_t = #{a in A : a - t in P_2}, b_t = s - K_t, d_t = #{u in A : 2u + t in A}, lambda_t = #{u in A : u + t not in A - A},
       q_t = #{u in A : u + t = +-1}, I_t = [t in A].
   * DT+: #{a in A : a - 2 not in P_2} = r - E+ - alpha + beta, alpha = [4 in W] + #{u in W : u + 3 in W} <= 1, beta = [-3 not in P_2].
   * CY: components of the graph u -> 2u + 2 on W: E+ = r - (#paths); cycle lengths distinct, divide N, 2^c <= floor(r/2) + 1.
   * Holes z (D(z) >= r + 3): C = |H_r| - |P_2|, extras T_z = H_{r+1} minus (z - A) with offsets t; for each extra: b_t <= C (1), AD d_t >= s - 2C - q_t,
     class of t (+-2 / -2w with w in W / -t in P_2 with a distinct representation / -t not in P_2), ACE e (d^2 - 2s) <= s^2 - 2s,
     MH when there are >= 2 holes, perfect shadow (e = 0): unique hole and the sigma +- 1 bound, SDR-E for t = 2: E+ = r - C - alpha + beta + R,
     and the next layer: C3 = |H_{r-1}| - |P_3|, |R2|, |R3|.  */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#define UNSEEN 1000000
static int M,D[1<<14],q[1<<14],cnt[1<<14]; static char inA[1<<14],mk[1<<14],mk2[1<<14];
static int md(long x){ x%=M; if(x<0)x+=M; return (int)x; }
int main(int c,char**v){ M=atoi(v[1]); int N=0; while((1<<N)-1<M) N++; static char L[4096];
  long tot=0,n0=0,acn=0,acbad=0,qbad=0,dsbad=0,dtbad=0,albad=0,cybad=0,cyc_pref=0,cyc_hist[8]={0},hole_pref=0;
  long tab[16][16]; memset(tab,0,sizeof tab); long ext=0,b1bad=0,adbad=0,cls[4]={0},acebad=0,mh=0,mhbad=0,ps=0,psbad=0,psmult=0,sdre=0,sdrebad=0;
  int verbose=getenv("V")!=NULL;
  while(fgets(L,sizeof L,stdin)){ if(strncmp(L,"PRE",3)) continue; int W[64],r=0; char*p=L+3,*e;
    for(;;){long x=strtol(p,&e,10); if(e==p)break; W[r++]=(int)x; p=e;}
    tot++; int pp=0; for(int i=0;i<r;i++) for(int j=0;j<r;j++) if((W[i]+2)%M==W[j]) pp++;
    if(pp) continue; n0++;
    int s=r+3, A[70]; A[0]=0; A[1]=1; A[2]=M-1; for(int i=0;i<r;i++) A[3+i]=W[i];
    for(int i=0;i<M;i++) D[i]=UNSEEN; D[0]=0; int h=0,t=0; q[t++]=0;
    while(h<t){int u=q[h++]; for(int j=1;j<s;j++){int w=(u+A[j])%M; if(D[w]==UNSEEN){D[w]=D[u]+1;q[t++]=w;}}}
    memset(inA,0,M); for(int i=0;i<s;i++) inA[A[i]]=1;
    memset(cnt,0,sizeof(int)*M); for(int i=0;i<s;i++) for(int j=0;j<s;j++) if(i!=j) cnt[md(A[i]-A[j])]++;
    for(int d=1;d<M;d++){ int lim=(d==1||d==M-1)?2:1; if(cnt[d]>lim) dsbad++; }
    /* AC for every admissible t */
    for(int tt=0;tt<M;tt++){ if(inA[md(-tt)]) continue; acn++;
      int K=0,d=0,lam=0,qq=0; for(int i=0;i<s;i++){ int a=A[i]; if(D[md(a-tt)]<=2) K++; if(inA[md(2L*a+tt)]) d++; int x=md(a+tt); if(!cnt[x]) lam++; if(x==1||x==M-1) qq++; }
      int I=inA[tt]; if(d!=s-2*(s-K)+lam-qq+2*I) acbad++; if(qq>1) qbad++; }
    /* DT+ */
    int Ep=0,Em=0; for(int i=0;i<r;i++) for(int j=0;j<r;j++){ if(i==j) continue; if(md(2L*W[i]+2)==W[j]) Ep++; if(md(2L*W[i]-2)==W[j]) Em++; }
    int e3=0,four=0; for(int i=0;i<r;i++){ if(W[i]==4) four=1; for(int j=0;j<r;j++) if(md(W[i]+3)==W[j]) e3++; }
    int alpha=four+e3, beta=D[md(-3)]>2; if(alpha>1) albad++;
    int out2=0; for(int i=0;i<s;i++) if(D[md(A[i]-2)]>2) out2++; if(out2!=r-Ep-alpha+beta) dtbad++;
    /* CY */
    { int nx[64],indeg[64]={0}; for(int i=0;i<r;i++){ nx[i]=-1; for(int j=0;j<r;j++) if(j!=i && md(2L*W[i]+2)==W[j]) nx[i]=j; if(md(2L*W[i]+2)==W[i]) nx[i]=i; }
      for(int i=0;i<r;i++) if(nx[i]>=0) indeg[nx[i]]++;
      int paths=0; for(int i=0;i<r;i++) if(indeg[i]==0) paths++;
      int seen[64]={0}, cyc=0, lens[64]; for(int i=0;i<r;i++){ if(seen[i]||indeg[i]==0) continue; /* walk */ int j=i,len=0,ok=1; while(!seen[j]){ seen[j]=1; len++; if(nx[j]<0){ok=0;break;} j=nx[j]; }
        if(ok && j==i) lens[cyc++]=len; }
      /* recount properly: cycles = components with no source */
      memset(seen,0,sizeof seen); for(int i=0;i<r;i++) if(indeg[i]==0){ int j=i; while(j>=0 && !seen[j]){ seen[j]=1; j=nx[j]; } }
      cyc=0; for(int i=0;i<r;i++) if(!seen[i]){ int j=i,len=0; while(!seen[j]){ seen[j]=1; len++; j=nx[j]; } lens[cyc++]=len; }
      int selfloop=0; for(int i=0;i<r;i++) if(nx[i]==i) selfloop=1;
      int Ep2=Ep+selfloop; if(Ep2!=r-paths) cybad++;
      if(cyc){ cyc_pref++; cyc_hist[cyc<7?cyc:7]++; if((1<<cyc)>r/2+1) cybad++; for(int a=0;a<cyc;a++){ if(N%lens[a]) cybad++; for(int b2=a+1;b2<cyc;b2++) if(lens[a]==lens[b2]) cybad++; } } }
    /* holes */
    int P2=0,P3=0,Hr=0,H1=0,Hr1=0; for(int z=0;z<M;z++){ if(D[z]<=2)P2++; if(D[z]<=3)P3++; if(D[z]>=r+1)Hr++; if(D[z]>=r+2)H1++; if(D[z]>=r)Hr1++; }
    int C=Hr-P2, C3=Hr1-P3; int nh=0,Z[64]; for(int z=0;z<M;z++) if(D[z]>=r+3){ if(nh<64) Z[nh]=z; nh++; }
    if(!nh) continue; hole_pref++;
    if(nh>=2){ mh++; if(C < (s-1-sqrt(3.0*s))/2) mhbad++; }
    for(int k=0;k<nh && k<64;k++){ int z=Z[k];
      memset(mk,0,M); for(int i=0;i<s;i++) mk[md(z-A[i])]=1;
      int ex=0,offs[1024]; for(int y=0;y<M;y++) if(D[y]>=r+2 && !mk[y]){ offs[ex++]=md(y-z); }
      if(k==0){ tab[C<15?C:15][ex<15?ex:15]++; }
      int dmin=s-2*C-1; if(dmin<0) dmin=0;
      if(ex && (long)ex*((long)dmin*dmin-2L*s) > (long)s*s-2L*s) acebad++;
      for(int a=0;a<ex;a++){ int tt=offs[a]; ext++;
        int K=0,d=0,qq=0; for(int i=0;i<s;i++){ if(D[md(A[i]-tt)]<=2) K++; if(inA[md(2L*A[i]+tt)]) d++; int x=md(A[i]+tt); if(x==1||x==M-1) qq++; }
        if(s-K>C) b1bad++; if(d<s-2*C-qq) adbad++;
        int cl; if(tt==2||tt==M-2) cl=0; else { int mt=md(-tt), dbl=0, dist=0; if(D[mt]<=2){ for(int i=0;i<s;i++) for(int j=0;j<s;j++) if(md(A[i]+A[j])==mt){ if(i==j) dbl=1; else dist=1; } cl= dist?2:1; } else cl=3; }
        cls[cl]++;
        if(verbose) printf("   extra z=%d t=%d class=%d b=%d d=%d q=%d C=%d\n",z,tt,cl,s-K,d,qq,C);
        if(tt==2){ sdre++; memset(mk2,0,M); for(int y=0;y<M;y++) if(D[md(y)]<=2) mk2[md(z-y)]=1; for(int i=0;i<s;i++) mk2[md(z+2-A[i])]=1;
          int R=0; for(int y=0;y<M;y++) if(D[y]>=r+1 && !mk2[y]) R++; if(Ep!=r-C-alpha+beta+R) sdrebad++;
          if(verbose) printf("   SDR-E z=%d: E+=%d r=%d C=%d alpha=%d beta=%d R=%d\n",z,Ep,r,C,alpha,beta,R); } }
      if(ex==0){ ps++; if(nh!=1) psmult++; int sig=0; for(int i=0;i<r;i++) sig=md(sig+W[i]); int x=md(z-sig); int lb=(D[md(x-1)]>2)+(D[md(x+1)]>2); if(C<lb) psbad++; }
      if(k==0){ /* next layer */ memset(mk,0,M); for(int y=0;y<M;y++) if(D[y]<=2) mk[md(z-y)]=1; int R2=0; for(int y=0;y<M;y++) if(D[y]>=r+1 && !mk[y]) R2++;
        memset(mk,0,M); for(int y=0;y<M;y++) if(D[y]<=3) mk[md(z-y)]=1; int R3=0; for(int y=0;y<M;y++) if(D[y]>=r && !mk[y]) R3++;
        printf("  hole-prefix holes=%d |H_{r+1}|=%d C=%d e=%d C3=%d |R2|=%d |R3|=%d E+=%d E-=%d alpha=%d beta=%d W=%s",nh,H1,C,ex,C3,R2,R3,Ep,Em,alpha,beta,L+3); } }
  }
  printf("M=%d prefixes=%ld p2=0: %ld | DS violations %ld | AC tests %ld violations %ld, q>1 %ld | DT+ violations %ld, alpha>1 %ld | CY violations %ld (prefixes with cycles %ld:",M,tot,n0,dsbad,acn,acbad,qbad,dtbad,albad,cybad,cyc_pref);
  for(int i=1;i<8;i++) printf(" c=%d:%ld",i,cyc_hist[i]); printf(")\n");
  printf(" hole prefixes %ld | (C,e) of the first hole:",hole_pref); for(int i=0;i<16;i++) for(int j=0;j<16;j++) if(tab[i][j]) printf(" (%d,%d):%ld",i,j,tab[i][j]); printf("\n");
  printf(" extras %ld: b_t>C %ld, AD fails %ld, ACE fails %ld | classes: +-2 %ld, -2a %ld, distinct-rep %ld, outside -P2 %ld | multi-hole %ld MH fails %ld | perfect shadows %ld (multi-hole %ld, sigma+-1 bound fails %ld) | SDR-E tests %ld fails %ld\n",
    ext,b1bad,adbad,acebad,cls[0],cls[1],cls[2],cls[3],mh,mhbad,ps,psmult,psbad,sdre,sdrebad);
  return 0; }
