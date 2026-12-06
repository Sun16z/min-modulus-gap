// AP-free sets with a QUAD.  (1) Is some Rule-1 witness pair using a QUAD?  (2) If not, does Codex's six-point
// formula fire (QUAD a+d=x+y, b=3a-d-x, t=4a-3d in C, six distinct)?  (3) number of QUADs; is the set killed at all.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int n,M,h,C[12],inC[1024]; long long apfree, withQ, quadUsed, noQuadUse, sixHit, sixMiss, oneQ, twoPlusQ, killedOther;
#define MR 8192
signed char R[MR][12]; unsigned NM[MR]; int isQ[MR], nr;
void push(signed char *v,int q){ if(nr>=MR) return; memcpy(R[nr],v,n); unsigned mm=0; for(int i=0;i<n;i++) if(v[i]<0) mm|=1u<<i; NM[nr]=mm; isQ[nr]=q; nr++; }
int isneg(int i,int j){ for(int t=0;t<n;t++) if(R[i][t]!=-R[j][t]) return 0; return 1; }
int head[1024], nxt[1<<12];
int mod(long x){ x%=M; if(x<0) x+=M; return (int)x; }
void leaf(void){
  for(int i=0;i<n;i++) for(int j=i+1;j<n;j++) if(inC[(int)((long)(C[i]+C[j])*h%M)]>=0) return;
  apfree++; nr=0; signed char v[12]; int nq=0;
  int qa[64],qb[64],qc[64],qd[64];
  for(int a=0;a<n;a++) for(int b=a+1;b<n;b++) for(int c=a+1;c<n;c++) for(int d=c+1;d<n;d++){ if(c==b||d==b) continue;
    if((C[a]+C[b]-C[c]-C[d])%M==0){ qa[nq]=a;qb[nq]=b;qc[nq]=c;qd[nq]=d; nq++; memset(v,0,n); v[a]=v[b]=1; v[c]=v[d]=-1; push(v,1); for(int i=0;i<n;i++) v[i]=-v[i]; push(v,1);} }
  if(!nq) return; withQ++; if(nq==1) oneQ++; else twoPlusQ++;
  int m=n-1;
  for(int a=0;a<n;a++){ int idx[12],k=0; for(int i=0;i<n;i++) if(i!=a) idx[k++]=i;
    for(int r=0;r<M;r++) head[r]=-1;
    for(unsigned U=0;U<(1u<<m);U++){ long s=0; for(int j=0;j<m;j++) if(U>>j&1) s+=C[idx[j]]-C[a]; int val=mod(s);
      for(int P=head[val];P>=0;P=nxt[P]){ unsigned S=P&~U,T=U&~P; int ss=__builtin_popcount(S),tt=__builtin_popcount(T);
        if(ss<tt){unsigned x=S;S=T;T=x;int y=ss;ss=tt;tt=y;}
        memset(v,0,n); for(int j=0;j<m;j++){ if(T>>j&1) v[idx[j]]=1; if(S>>j&1) v[idx[j]]=-1; } v[a]=ss-tt; push(v,0);
        if(ss-tt<=1){ for(int i=0;i<n;i++) v[i]=-v[i]; push(v,0);} }
      nxt[U]=head[val]; head[val]=U; } }
  int used=0, killed=0;
  for(int i=0;i<nr;i++) for(int j=i+1;j<nr;j++) if(!(NM[i]&NM[j])&&!isneg(i,j)){ killed=1; if(isQ[i]||isQ[j]) used=1; }
  if(used){ quadUsed++; return; }
  noQuadUse++; if(killed) killedOther++;
  int hit=0;
  for(int q=0;q<nq&&!hit;q++){ int P4[4]={qa[q],qb[q],qc[q],qd[q]};
    // QUAD a+d = x+y: a,d one side, x,y the other; try all orientations
    int sides[2][2]={{P4[0],P4[1]},{P4[2],P4[3]}};
    for(int s=0;s<2&&!hit;s++) for(int o=0;o<2&&!hit;o++) for(int p=0;p<2&&!hit;p++){
      int A=sides[s][o], D=sides[s][1-o], X=sides[1-s][p], Y=sides[1-s][1-p];
      int b=mod(3L*C[A]-C[D]-C[X]), t=mod(4L*C[A]-3L*C[D]);
      if(inC[b]>=0&&inC[t]>=0){ int pts[6]={C[A],C[D],C[X],C[Y],b,t}, dist=1; for(int u=0;u<6;u++) for(int w=u+1;w<6;w++) if(pts[u]==pts[w]) dist=0; if(dist) hit=1; } } }
  if(hit) sixHit++; else sixMiss++; }
void rec(int k,int last){ if(k==n){ for(int i=0;i<n;i++) inC[C[i]]=i; leaf(); for(int i=0;i<n;i++) inC[C[i]]=-1; return;} for(int x=last+1;x<M;x++){C[k]=x;rec(k+1,x);} }
int main(int argc,char**argv){ n=atoi(argv[1]); M=(1<<(n-1))-1; h=(M+1)/2; for(int i=0;i<M;i++) inC[i]=-1; C[0]=0; rec(1,0);
  printf("n=%d: AP-free %lld, with QUAD %lld (exactly one %lld, two or more %lld); a witness uses a QUAD %lld; no witness uses a QUAD %lld (killed otherwise %lld): six-point formula fires %lld, misses %lld\n",
    n,apfree,withQ,oneQ,twoPlusQ,quadUsed,noQuadUse,killedOther,sixHit,sixMiss); }
