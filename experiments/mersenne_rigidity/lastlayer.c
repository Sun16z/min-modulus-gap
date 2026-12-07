// Usage: cc -O2 -o lastlayer lastlayer.c && ./lastlayer n y   (notes §6.49)
//   DUMP=1 ./lastlayer 8 1 | grep ^UNC > unc8.txt && python3 r11_whichF.py unc8.txt
//   DUMPALL=1 ./lastlayer 8 1 | grep ^PRE   lists every one-AP (DU) prefix and skips the extension test
// One-AP (DU) prefixes {-y,0,y} ⊔ W0, |W0| = n-4: legal last points (Lemma EX), shape of the new AP,
// and how much the weighted EX-Gap set covers. x already forbidden by EX-Gap (proved) is skipped.
// Usage: cc -O2 -o du_y du_y.c && ./du_y n y   (notes §6.47)
// Enumerate C = {-y,0,y} ⊔ W mod M = 2^(n-1)-1, |W| = n-3, W increasing,
// satisfying (DU) for the AP -y + y = 2*0 via Codex's exact criterion (§6.46):
//   subset sums of W injective, and for all U ⊆ W, x ∈ {±y} ∪ (W\U): D(s(U) - x) >= |U| + 1,
// where D(t) = least number of terms from {±y} ∪ W (with repetition) summing to t mod M.
// The criterion is monotone in W, so it prunes at every level. Prints survivors and whether
// each is an affine image of the binary set {0,1,2,4,...,2^(n-2)}.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static int n, M, w, Y;
static int W[32];
static long long nodes, surv, nonbin;
static int isbin[1<<12];
static int binset[32];
static int check(int k){
  // subset sums
  static int ss[1<<12], rk[1<<12]; static int seen[1<<12];
  memset(seen,0,sizeof(int)*M);
  for(int U=0;U<(1<<k);U++){ int s=0,r=0; for(int i=0;i<k;i++) if(U>>i&1){s+=W[i];r++;} s%=M; if(seen[s]) return 0; seen[s]=1; ss[U]=s; rk[U]=r; }
  // BFS D
  static int D[1<<12], q[1<<12]; for(int t=0;t<M;t++) D[t]=1<<20;
  int h=0,tl=0; D[0]=0; q[tl++]=0;
  int g[34]; int ng=0; g[ng++]=Y; g[ng++]=M-Y; for(int i=0;i<k;i++) g[ng++]=W[i];
  while(h<tl){int t=q[h++]; for(int j=0;j<ng;j++){int u=(t+g[j])%M; if(D[u]>D[t]+1){D[u]=D[t]+1;q[tl++]=u;}}}
  for(int U=0;U<(1<<k);U++){
    int need=rk[U]+1;
    if(D[(ss[U]-Y+M)%M]<need) return 0;
    if(D[(ss[U]+Y)%M]<need) return 0;
    for(int i=0;i<k;i++) if(!(U>>i&1)) if(D[(ss[U]-W[i]+M)%M]<need) return 0;
  }
  return 1;
}
static int affine_binary(void){
  int C[32]; C[0]=M-Y;C[1]=0;C[2]=Y; for(int i=0;i<w;i++) C[3+i]=W[i];
  static char inC[1<<12]; memset(inC,0,M); for(int i=0;i<n;i++) inC[C[i]]=1;
  for(int u=1;u<M;u++){ // unit check
    int a=u,b=M; while(b){int t=a%b;a=b;b=t;} if(a!=1) continue;
    for(int c=0;c<M;c++){ int ok=1; for(int i=0;i<n&&ok;i++){ long v=((long)u*binset[i]+c)%M; if(!inC[v]) ok=0;} if(ok) return 1; }
  }
  return 0;
}

static long long pref, ext, shape[8], Ehist[64], gapcov1, gapcov2, free1, free2, hist2[64];
static int nAP_with(int *C,int k,int xi){ // count 3-APs a+b=2c among C[0..k-1] that involve index xi (xi<0: all)
  int c=0; for(int i=0;i<k;i++)for(int j=i+1;j<k;j++)for(int m=0;m<k;m++){ if(m==i||m==j) continue;
    if((C[i]+C[j])%M==(2*C[m])%M && (xi<0||i==xi||j==xi||m==xi)) c++; } return c; }
static void rec(int k,int lo){
  if(k==w-1){
    int C[32]; C[0]=M-Y;C[1]=0;C[2]=Y; for(int i=0;i<k;i++) C[3+i]=W[i];
    if(nAP_with(C,3+k,-1)!=1) return;
    pref++; int E=0;
    if(getenv("DUMPALL")){ printf("PRE"); for(int i=0;i<k;i++) printf(" %d",W[i]); printf("\n"); return; }
    static char cov1[1<<13], cov2[1<<13];
    { memset(cov1,0,M); memset(cov2,0,M);
      int K=1<<k; static int sB[1<<12], rB[1<<12];
      for(int U=0;U<K;U++){int s0=0,r=0; for(int i=0;i<k;i++) if(U>>i&1){s0+=W[i];r++;} sB[U]=s0%M; rB[U]=r;}
      for(int A=0;A<K;A++) for(int Bm=0;Bm<K;Bm++){ if(A&Bm) continue; int d=rB[A]-rB[Bm]; int T=1+(d-1<0?1-d:d-1);
        int base=(sB[A]-sB[Bm]+M)%M;
        for(int t=-1;t<=1;t++) cov1[((base+t*Y)%M+M)%M]=1;
        for(int t=-T;t<=T;t++) cov2[(int)(((base+(long)t*Y)%M+M)%M)]=1; }
      cov1[0]=cov1[Y]=cov1[M-Y]=1; cov2[0]=cov2[Y]=cov2[M-Y]=1;
      int f1=0,f2=0; for(int t=0;t<M;t++){f1+=!cov1[t]; f2+=!cov2[t];}
      if(f1==0) gapcov1++; if(f2==0) gapcov2++; free1+=f1; free2+=f2;
      if(f2<64) hist2[f2]++; }
    {int f2=0; for(int t=0;t<M;t++) f2+=!cov2[t]; if(getenv("DUMP") && f2>0){ printf("UNC"); for(int i=0;i<k;i++) printf(" %d",W[i]); printf(" |"); for(int t=0;t<M;t++) if(!cov2[t]) printf(" %d",t); printf("\n"); }}
    for(int x=1;x<M;x++){ if(x==Y||x==M-Y) continue; int dup=0; for(int i=0;i<k;i++) if(W[i]==x) dup=1; if(dup) continue;
      if(cov2[x]) continue; /* EX-Gap (proved) already forbids x */
      W[k]=x; if(!check(k+1)) continue; E++; ext++;
      C[3+k]=x; int n0=3+k+1;
      // shapes: A: x midpoint with ends ±y and t∈W0∪{0}  (2x = εy + t)
      //         B: x end, midpoint w∈W0, other end ±y     (εy + x = 2w)
      //         C: no AP at all through x (DU-2 counterexample)
      //         D: some other AP through x
      int A=0,B=0; for(int e=0;e<2;e++){ int ey=e?M-Y:Y;
        for(int t=0;t<n0;t++){ if(t==0||t==2) continue; if(C[t]==x) continue; if((ey+C[t])%M==(2*x)%M) A=1; }
        for(int t=3;t<3+k;t++) if((ey+x)%M==(2*C[t])%M) B=1; }
      int any=nAP_with(C,n0,3+k);
      if(!any) { shape[2]++; printf("COUNTEREX W0+x:"); for(int i=0;i<=k;i++) printf(" %d",W[i]); printf("\n"); }
      else if(A&&B) shape[3]++; else if(A) shape[0]++; else if(B) shape[1]++; else shape[4]++;
    }
    Ehist[E<63?E:63]++;
    return;
  }
  for(int x=lo;x<=M-1;x++){ if(x==Y||x==M-Y) continue; W[k]=x; if(check(k+1)) rec(k+1,x+1); }
}
int main(int argc,char**argv){
  n=atoi(argv[1]); Y=atoi(argv[2]); M=(1<<(n-1))-1; w=n-3;
  rec(0,1);
  printf("n=%d y=%d one-AP DU prefixes=%lld legal extensions=%lld\n",n,Y,pref,ext);
  printf("  2x=±y+t only: %lld | ±y+x=2w only: %lld | both: %lld | other AP through x: %lld | NO AP (counterex): %lld\n",shape[0],shape[1],shape[3],shape[4],shape[2]);
  printf("  prefixes fully covered by B-B+{0,±y}: %lld (avg uncovered %.2f); by weighted EX-Gap: %lld (avg uncovered %.2f)\n",gapcov1,(double)free1/pref,gapcov2,(double)free2/pref);
  printf("  EX-Gap uncovered histogram:"); for(int i=0;i<64;i++) if(hist2[i]) printf(" %d:%lld",i,hist2[i]); printf("\n");
  printf("  |E| histogram:"); for(int i=0;i<64;i++) if(Ehist[i]) printf(" %d:%lld",i,Ehist[i]); printf("\n");
}
