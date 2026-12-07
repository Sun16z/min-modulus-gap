/* sgpath.c: all one-AP (DU) prefixes with p2 = 0 (y = 1) whose elements form one signed doubling path
   w_{i+1} = 2 w_i + 2 eps_i (eps = +-1), for M = 2^(n-1) - 1, |W| = r = n - 4.  Reports how many, and those with
   sum_j m_j <= 0.  DU is checked by sequential Lemma SB insertion (same test as r12_chk.c).  Usage: ./sgpath n */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define UNSEEN 1000000
static int M,D[1<<15],q[1<<15]; static char mem[1<<15];
static void bfs(int*W,int r){ int G[64],g=0; G[g++]=1; G[g++]=M-1; for(int i=0;i<r;i++)G[g++]=W[i];
  for(int i=0;i<M;i++)D[i]=UNSEEN; D[0]=0; int h=0,t=0; q[t++]=0;
  while(h<t){int u=q[h++]; for(int j=0;j<g;j++){int v=u+G[j]; if(v>=M)v-=M; if(D[v]==UNSEEN){D[v]=D[u]+1;q[t++]=v;}}}}
static int legal(int*W,int r,int x){ long s=0; for(int i=0;i<r;i++) s+=W[i]; s%=M;
  if(D[(s+x)%M] < r+3) return 0;
  for(int k=1;k<=r+1;k++){ long z=((s-(long)k*x)%M+M)%M; if(D[z] <= r+1-k) return 0; } return 1; }
static int cmp(const void*a,const void*b){return *(int*)a-*(int*)b;}
typedef struct { int w[16]; } Set; static Set *found; static long nf=0, cap=0;
/* round-17 red team (ChatGPT): qsort was given memcmp, which takes three arguments - undefined behaviour. Fixed comparator: */
static int sort_r; static int cmp_set(const void*pa,const void*pb){ const Set*a=pa,*b=pb; for(int i=0;i<sort_r;i++){ if(a->w[i]<b->w[i]) return -1; if(a->w[i]>b->w[i]) return 1; } return 0; }
int main(int c,char**v){ int n=atoi(v[1]); M=(1<<(n-1))-1; int r=n-4;
  for(int w0=2; w0<M-1; w0++) for(int sg=0; sg<(1<<(r-1)); sg++){
    int W[16]; W[0]=w0; int ok=1;
    for(int i=1;i<r;i++){ int e=(sg>>(i-1)&1)?1:-1; W[i]=(int)(((2L*W[i-1]+2*e)%M+M)%M); }
    memset(mem,0,M); mem[0]=mem[1]=mem[M-1]=1;
    for(int i=0;i<r && ok;i++){ if(mem[W[i]]) ok=0; else mem[W[i]]=1; }
    if(!ok) continue;
    for(int i=0;i<r && ok;i++) if(mem[(W[i]+2)%M] && W[i]+2!=M+1 && (W[i]+2)%M!=0 && (W[i]+2)%M!=1 && (W[i]+2)%M!=M-1) ok=0; /* p2 within W */
    if(!ok) continue;
    /* one AP: among C = {-1,0,1} u W, count a+c = 2b with a != c (ordered), must be 2 (the AP -1,0,1) */
    int C[20],cc=0; C[cc++]=M-1; C[cc++]=0; C[cc++]=1; for(int i=0;i<r;i++) C[cc++]=W[i]; int aps=0;
    for(int a=0;a<cc;a++) for(int b=0;b<cc;b++){ if(a==b) continue; long t=((2L*C[b]-C[a])%M+M)%M; if(t!=C[a] && t!=C[b] && mem[t]) aps++; }
    if(aps!=2) continue;
    int S[16]; memcpy(S,W,sizeof(int)*r); qsort(S,r,sizeof(int),cmp);
    int P[16],pr=0; for(int i=0;i<r && ok;i++){ bfs(P,pr); if(!legal(P,pr,S[i])) ok=0; P[pr++]=S[i]; }
    if(!ok) continue;
    if(nf==cap){ cap=cap?2*cap:1024; found=realloc(found,cap*sizeof(Set)); } memcpy(found[nf].w,S,sizeof(int)*r); nf++; }
  sort_r=r; qsort(found,nf,sizeof(Set),cmp_set);
  long uniq=0,neg=0;
  for(long i=0;i<nf;i++){ if(i && !cmp_set(&found[i],&found[i-1])) continue; uniq++;
    bfs(found[i].w,r); int Pc[80]={0}; for(int z=0;z<M;z++) Pc[D[z]<79?D[z]:79]++; for(int j=1;j<80;j++) Pc[j]+=Pc[j-1];
    long sm=0; int mx=-1000000; for(int j=1;j<=r+1;j++){ int m=Pc[j]+Pc[r+2-j]-M; sm+=m; if(m>mx)mx=m; }
    if(sm<=0){ neg++; printf("  sum<=0: sum=%ld max=%d W=",sm,mx); for(int k=0;k<r;k++) printf(" %d",found[i].w[k]); printf("\n"); } }
  printf("n=%d M=%d signed-path one-AP (DU) p2=0 prefixes: %ld, with sum m_j <= 0: %ld\n",n,M,uniq,neg);
  return 0; }
