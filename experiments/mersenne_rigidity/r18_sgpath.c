/* r18_sgpath.c: signed doubling paths w_{i+1} = 2 w_i + 2 eps_i (y = 1, M = 2^(n-1) - 1, r = n - 4).
   Fixes the round-17 red-team bug in r17_sgpath.c (qsort was given memcmp, which takes 3 arguments).
   Adds: a distinct-subset-sum prefilter (necessary for (DU)); PAIRS = number of (w_0, eps) pairs whose elements are distinct,
   avoid {-1,0,1} and satisfy (DU) (ChatGPT's Root Sieve count); SAME=1 restricts to constant signs; m_1 and |H_{r+1}|.
   Usage: [SAME=1] [LIST=1] ./r18_sgpath n */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define UNSEEN 1000000
static int M,D[1<<20],q[1<<20]; static char mem[1<<20]; static unsigned char ss[1<<20];
static void bfs(int*W,int r){ int G[64],g=0; G[g++]=1; G[g++]=M-1; for(int i=0;i<r;i++)G[g++]=W[i];
  for(int i=0;i<M;i++)D[i]=UNSEEN; D[0]=0; int h=0,t=0; q[t++]=0;
  while(h<t){int u=q[h++]; for(int j=0;j<g;j++){int v=u+G[j]; if(v>=M)v-=M; if(D[v]==UNSEEN){D[v]=D[u]+1;q[t++]=v;}}}}
static int legal(int*W,int r,int x){ long s=0; for(int i=0;i<r;i++) s+=W[i]; s%=M;
  if(D[(s+x)%M] < r+3) return 0;
  for(int k=1;k<=r+1;k++){ long z=((s-(long)k*x)%M+M)%M; if(D[z] <= r+1-k) return 0; } return 1; }
static int cmpi(const void*a,const void*b){return *(const int*)a-*(const int*)b;}
typedef struct { int w[20]; int sg; } Set; static Set *found; static long nf=0, cap=0; static int sort_r;
/* round-18 red team (ChatGPT): the old test w[0]==6 && w[1]==14 also matched e.g. {6,14,26,50}; compare every element */
static int is_binary(const int*W,int r){ int bn=1,mi=1; for(int i=0;i<r;i++){ int ex=(1<<(i+3))-2; if(W[i]!=ex) bn=0; if(W[r-1-i]!=M-ex) mi=0; } return bn||mi; }
static int cmp_set(const void*pa,const void*pb){ const Set*a=pa,*b=pb; for(int i=0;i<sort_r;i++){ if(a->w[i]<b->w[i]) return -1; if(a->w[i]>b->w[i]) return 1; } return 0; }
int main(int c,char**v){ int n=atoi(v[1]); M=(1<<(n-1))-1; int r=n-4; int same=getenv("SAME")!=NULL, list=getenv("LIST")!=NULL;
  long pairs=0;
  for(int w0=2; w0<M-1; w0++) for(int sg=0; sg<(1<<(r-1)); sg++){
    if(same && sg!=0 && sg!=(1<<(r-1))-1) continue;
    int W[20]; W[0]=w0; int ok=1;
    for(int i=1;i<r;i++){ int e=(sg>>(i-1)&1)?1:-1; W[i]=(int)(((2L*W[i-1]+2*e)%M+M)%M); }
    for(int i=0;i<r;i++) if(W[i]==0||W[i]==1||W[i]==M-1) ok=0;
    for(int i=0;i<r && ok;i++) for(int j=0;j<i;j++) if(W[i]==W[j]) ok=0;
    if(!ok) continue;
    /* distinct subset sums */
    memset(ss,0,M); ss[0]=1; int nb=1; static int sums[1<<20]; sums[0]=0;
    for(int i=0;i<r && ok;i++){ for(int k=0;k<nb;k++){ int z=sums[k]+W[i]; if(z>=M) z-=M; if(ss[z]){ok=0;break;} ss[z]=1; sums[nb+k]=z; } nb*=2; }
    if(!ok) continue;
    int S[20]; memcpy(S,W,sizeof(int)*r); qsort(S,r,sizeof(int),cmpi);
    int P[20],pr=0; for(int i=0;i<r && ok;i++){ bfs(P,pr); if(!legal(P,pr,S[i])) ok=0; P[pr++]=S[i]; }
    if(!ok) continue;
    pairs++;
    memset(mem,0,M); mem[0]=mem[1]=mem[M-1]=1; for(int i=0;i<r;i++) mem[W[i]]=1;
    for(int i=0;i<r && ok;i++){ int z=(W[i]+2)%M; if(z!=0 && z!=1 && z!=M-1 && mem[z]) ok=0; }
    if(!ok) continue;
    int C[24],cc=0; C[cc++]=M-1; C[cc++]=0; C[cc++]=1; for(int i=0;i<r;i++) C[cc++]=W[i]; int aps=0;
    for(int a=0;a<cc;a++) for(int b=0;b<cc;b++){ if(a==b) continue; long t=((2L*C[b]-C[a])%M+M)%M; if(t!=C[a] && t!=C[b] && mem[t]) aps++; }
    if(aps!=2) continue;
    if(nf==cap){ cap=cap?2*cap:1024; found=realloc(found,cap*sizeof(Set)); } memset(&found[nf],0,sizeof(Set)); memcpy(found[nf].w,S,sizeof(int)*r); found[nf].sg=sg; nf++; }
  sort_r=r; qsort(found,nf,sizeof(Set),cmp_set);
  long loose=0; long uniq=0,neg=0,mxneg=0,m1neg=0; int minm1=1<<30; long hist[64]={0};
  for(long i=0;i<nf;i++){ if(i && !cmp_set(&found[i],&found[i-1])) continue; uniq++;
    bfs(found[i].w,r); int Pc[80]={0}; for(int z=0;z<M;z++) Pc[D[z]<79?D[z]:79]++; for(int j=1;j<80;j++) Pc[j]+=Pc[j-1];
    long sm=0; int mx=-1000000; for(int j=1;j<=r+1;j++){ int m=Pc[j]+Pc[r+2-j]-M; sm+=m; if(m>mx)mx=m; }
    int m1=Pc[1]+Pc[r+1]-M, Hr1=M-Pc[r+1]; int isbn=is_binary(found[i].w,r); if(!isbn && found[i].w[0]==6 && found[i].w[1]==14) loose++; if(!isbn && found[i].w[r-1]==M-6 && found[i].w[r-2]==M-14) loose++;
    if(sm<=0) neg++; if(mx<=0) mxneg++; if(m1<=0) m1neg++; if(!isbn && m1<minm1) minm1=m1; hist[Hr1<63?Hr1:63]++; /* 63 = overflow bucket (>= 63) */
    if(list || sm<=0 || m1<=0){ printf("  %s sum=%ld max=%d m1=%d |H_{r+1}|=%d W=", (sm<=0||m1<=0)?"FLAG":"", sm,mx,m1,Hr1); for(int k=0;k<r;k++) printf(" %d",found[i].w[k]); printf("\n"); } }
  printf("n=%d M=%d %s pairs(distinct,DU)=%ld | one-AP p2=0 prefixes %ld | sum<=0 %ld | max<=0 %ld | m1<=0 %ld | min m1 off BN %d\n",n,M,same?"SAME":"ALL",pairs,uniq,neg,mxneg,m1neg,minm1);
  printf("  non-binary sets the old test called binary: %ld\n",loose); printf("  |H_{r+1}| histogram (63 = 63 or more):"); for(int k=0;k<64;k++) if(hist[k]) printf(" %d:%ld",k,hist[k]); printf("\n");
  return 0; }
