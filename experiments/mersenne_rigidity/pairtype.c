// For AP-free QUAD-free n-sets containing 0 mod M=2^(n-1)-1: classify minimum-|N| CUBE relations by
// (maxcoef, npos) and test success: (in) partner r' in the cube of some b in N(r) with N(r') ∩ N(r) = ∅, not antipodal;
// (any) partner among all collected relations.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int n,M,h,C[12],inC[1024];
#define MR 4096
signed char R[12][MR][12]; unsigned NM[12][MR]; int nr[12];
int head[1024], nxt[1<<12];
void collect(int a){ int m=n-1, idx[12],k=0; signed char v[12]; nr[a]=0; for(int i=0;i<n;i++) if(i!=a) idx[k++]=i;
  for(int r=0;r<M;r++) head[r]=-1;
  for(unsigned U=0;U<(1u<<m);U++){ long s=0; for(int j=0;j<m;j++) if(U>>j&1) s+=C[idx[j]]-C[a]; int val=((s%M)+M)%M;
    for(int P=head[val];P>=0;P=nxt[P]){ unsigned S=P&~U,T=U&~P; int ss=__builtin_popcount(S),tt=__builtin_popcount(T);
      if(ss<tt){unsigned x=S;S=T;T=x;int y=ss;ss=tt;tt=y;}
      memset(v,0,n); for(int j=0;j<m;j++){ if(T>>j&1) v[idx[j]]=1; if(S>>j&1) v[idx[j]]=-1; } v[a]=ss-tt;
      for(int sg=0;sg<(ss-tt<=1?2:1);sg++){ if(sg) for(int i=0;i<n;i++) v[i]=-v[i];
        if(nr[a]<MR){ memcpy(R[a][nr[a]],v,n); unsigned mm=0; for(int i=0;i<n;i++) if(v[i]<0) mm|=1u<<i; NM[a][nr[a]]=mm; nr[a]++; } } }
    nxt[U]=head[val]; head[val]=U; } }
int isneg(signed char *x, signed char *y){ for(int t=0;t<n;t++) if(x[t]!=-y[t]) return 0; return 1; }
int same(signed char *x, signed char *y){ return memcmp(x,y,n)==0; }

long long tested, c223, c33; int pr;
#define NT 1000
long long cov[NT][NT]; long long purepure, purepure_disj;
int tcode(signed char*r){ int mc=0,np=0,nn=0; for(int i=0;i<n;i++){ if(r[i]>0){np++; if(r[i]>mc) mc=r[i];} if(r[i]<0) nn++; } return mc*100+np*10+nn; }
void leaf(void){
  for(int i=0;i<n;i++) for(int j=i+1;j<n;j++) if(inC[(int)((long)(C[i]+C[j])*h%M)]>=0) return;
  for(int a=0;a<n;a++) for(int b=a+1;b<n;b++) for(int c=a+1;c<n;c++) for(int d=c+1;d<n;d++){ if(c==b||d==b) continue; if((C[a]+C[b]-C[c]-C[d])%M==0) return; }
  tested++; for(int a=0;a<n;a++) collect(a);
  static signed char L[20000][12]; static unsigned LN[20000]; static int LT[20000]; int nl=0;
  for(int a=0;a<n;a++) for(int i=0;i<nr[a];i++){ int dup=0; for(int q=0;q<nl;q++) if(same(L[q],R[a][i])){dup=1;break;} if(!dup&&nl<20000){ memcpy(L[nl],R[a][i],n); LN[nl]=NM[a][i]; LT[nl]=tcode(R[a][i]); nl++; } }
  static char seen[NT][NT]; memset(seen,0,sizeof seen);
  for(int p=0;p<nl;p++) for(int q=p+1;q<nl;q++) if(!(LN[p]&LN[q]) && !isneg(L[p],L[q])){ int x=LT[p],y=LT[q]; if(x>y){int t=x;x=y;y=t;} seen[x][y]=1; }
  for(int x=0;x<NT;x++) for(int y=x;y<NT;y++) if(seen[x][y]) cov[x][y]++;
  int f223=0,f33=0,fmin=0; for(int x=0;x<NT;x++) for(int y=x;y<NT;y++) if(seen[x][y]){ if(x==223||y==223) f223=1; if(x%10==3&&y%10==3) f33=1; }
  for(int y=0;y<NT;y++) if(seen[223][y]||seen[y<223?y:223][y<223?223:y]) {}
  c223+=f223; c33+=f33; if(!f33 && pr<5){pr++; printf("no-33: C="); for(int i=0;i<n;i++) printf(" %d",C[i]); printf("\n");}
}
void rec(int k,int last){ if(k==n){ for(int i=0;i<n;i++) inC[C[i]]=i; leaf(); for(int i=0;i<n;i++) inC[C[i]]=-1; return;} for(int x=last+1;x<M;x++){C[k]=x;rec(k+1,x);} }
int main(int argc,char**argv){ n=atoi(argv[1]); M=(1<<(n-1))-1; h=(M+1)/2; for(int i=0;i<M;i++) inC[i]=-1; C[0]=0; rec(1,0);
  printf("n=%d sets %lld pair-with-223 %lld both|N|=3 %lld\n",n,tested,c223,c33); for(int x=0;x<NT;x++) for(int y=x;y<NT;y++) if(cov[x][y]) printf("%03d %03d %lld\n",x,y,cov[x][y]); }
