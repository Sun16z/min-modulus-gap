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
// stats
long long tested; long long cls_present[10][12], cls_all_in[10][12], cls_any_in[10][12], cls_all_any[10][12];
long long rel_tot[10][12], rel_ok_in[10][12], rel_ok_any[10][12];
long long rule_maxK_all, rule_maxK_any; int printed;
void leaf(void){
  for(int i=0;i<n;i++) for(int j=i+1;j<n;j++) if(inC[(int)((long)(C[i]+C[j])*h%M)]>=0) return;
  for(int a=0;a<n;a++) for(int b=a+1;b<n;b++) for(int c=a+1;c<n;c++) for(int d=c+1;d<n;d++){ if(c==b||d==b) continue; if((C[a]+C[b]-C[c]-C[d])%M==0) return; }
  tested++; for(int a=0;a<n;a++) collect(a);
  int mins=99; for(int a=0;a<n;a++) for(int i=0;i<nr[a];i++){ int s=__builtin_popcount(NM[a][i]); if(s<mins) mins=s; }
  // distinct min relations
  static signed char L[2048][12]; static int la[2048]; int nl=0;
  for(int a=0;a<n;a++) for(int i=0;i<nr[a];i++) if(__builtin_popcount(NM[a][i])==mins){ int dup=0; for(int q=0;q<nl;q++) if(same(L[q],R[a][i])){dup=1;break;} if(!dup&&nl<2048){ memcpy(L[nl],R[a][i],n); la[nl]=a; nl++; } }
  int pres[10][12]={{0}}, allin[10][12], anyin[10][12]={{0}}, allany[10][12]; for(int x=0;x<10;x++) for(int y=0;y<12;y++){allin[x][y]=1;allany[x][y]=1;}
  int maxK=0; int okin[2048], kk[2048];
  for(int q=0;q<nl;q++){ signed char *r=L[q]; unsigned S=0; int mc=0,np=0; for(int i=0;i<n;i++){ if(r[i]<0) S|=1u<<i; if(r[i]>0){np++; if(r[i]>mc) mc=r[i];} }
    int si=0, sa=0;
    for(int b=0;b<n&&!si;b++) if(S>>b&1) for(int j=0;j<nr[b];j++) if(!(NM[b][j]&S) && !isneg(r,R[b][j])){ si=1; break; }
    sa=si; for(int b=0;b<n&&!sa;b++) for(int j=0;j<nr[b];j++) if(!(NM[b][j]&S) && !isneg(r,R[b][j])){ sa=1; break; }
    pres[mc][np]=1; if(!si) allin[mc][np]=0; else anyin[mc][np]=1; if(!sa) allany[mc][np]=0;
    rel_tot[mc][np]++; rel_ok_in[mc][np]+=si; rel_ok_any[mc][np]+=sa; okin[q]=si; kk[q]=mc; if(mc>maxK) maxK=mc;
    if(!si && printed<8 && n==6){ printed++; printf("fail-in: C="); for(int i=0;i<n;i++) printf(" %d",C[i]); printf("  r="); for(int i=0;i<n;i++) printf(" %d",r[i]); printf(" (any:%d)\n",sa); } }
  for(int x=0;x<10;x++) for(int y=0;y<12;y++) if(pres[x][y]){ cls_present[x][y]++; cls_all_in[x][y]+=allin[x][y]; cls_any_in[x][y]+=anyin[x][y]; cls_all_any[x][y]+=allany[x][y]; }
  int a1=1,a2=0; for(int q=0;q<nl;q++) if(kk[q]==maxK){ if(!okin[q]) a1=0; else a2=1; } rule_maxK_all+=a1; rule_maxK_any+=a2;
}
void rec(int k,int last){ if(k==n){ for(int i=0;i<n;i++) inC[C[i]]=i; leaf(); for(int i=0;i<n;i++) inC[C[i]]=-1; return;} for(int x=last+1;x<M;x++){C[k]=x;rec(k+1,x);} }
int main(int argc,char**argv){ n=atoi(argv[1]); M=(1<<(n-1))-1; h=(M+1)/2; for(int i=0;i<M;i++) inC[i]=-1; C[0]=0; rec(1,0);
  printf("n=%d AP-free QUAD-free sets with 0: %lld\n",n,tested);
  printf("class(maxcoef,npos): sets-present  all-in  some-in  all-any | relations ok-in ok-any / total\n");
  for(int x=0;x<10;x++) for(int y=0;y<12;y++) if(cls_present[x][y]) printf("  (%d,%d): %lld  %lld  %lld  %lld | %lld %lld / %lld\n",x,y,cls_present[x][y],cls_all_in[x][y],cls_any_in[x][y],cls_all_any[x][y],rel_ok_in[x][y],rel_ok_any[x][y],rel_tot[x][y]);
  printf("rule 'every min relation with max maxcoef works (in)': %lld / %lld ; some such works: %lld\n",rule_maxK_all,tested,rule_maxK_any); }
