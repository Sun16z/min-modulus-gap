// Classify near-perfect anchors: n-sets C of Z/M (M = 2^(n-1)-1), anchor 0 in C, whose anchored cube at 0
// has only full / near-full collisions.  Test whether C is one of the canonical forms
//   F: C = u{0,1,2,4,...,2^(m-1)}            (u a unit)
//   N: C = y{0,1,2,4,...,2^(m-2),2^(m-1)+1}  (y a unit, partner of 0 is y)
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int n, m, M; int Y[16]; long long found, canonF, canonN, other; int C[16]; int first[1<<16];
int anchorOK0(void){ for(int r=0;r<M;r++) first[r]=-1;
  for(unsigned U=0;U<(1u<<m);U++){ long s=0; for(int j=0;j<m;j++) if(U>>j&1) s+=Y[j]; int v=s%M;
    if(first[v]<0){ first[v]=U; continue; }
    unsigned P=first[v], S=P&~U, T=U&~P; int ss=__builtin_popcount(S), tt=__builtin_popcount(T);
    if(ss<tt){ unsigned x=S; S=T; T=x; int y=ss; ss=tt; tt=y; }
    if(!(T==0 && ss>=m-1)) return 0; }
  return 1; }
int gcd(int a,int b){ while(b){int t=a%b;a=b;b=t;} return a; }
int sameset(int *A,int *B,int k){ // A, B sets of residues (size k)
  int used[16]={0}; for(int i=0;i<k;i++){ int f=0; for(int j=0;j<k;j++) if(!used[j]&&A[i]==B[j]){used[j]=1;f=1;break;} if(!f) return 0;} return 1; }
void leaf(void){ if(!anchorOK0()) return; found++;
  long s=0; for(int i=0;i<m;i++) s+=Y[i]; s%=M; int base[16], img[16];
  if(s==0){ base[0]=1; for(int i=1;i<m;i++) base[i]=base[i-1]*2; 
    for(int u=1;u<M;u++){ if(gcd(u,M)!=1) continue; for(int i=0;i<m;i++) img[i]=(int)((long)u*base[i]%M); if(sameset(img,Y,m)){ canonF++; return; } } }
  else { int y=(int)s; base[0]=1; for(int i=1;i<m-1;i++) base[i]=base[i-1]*2; base[m-1]=(1<<(m-1))+1;
    for(int i=0;i<m;i++) img[i]=(int)((long)y*base[i]%M); if(sameset(img,Y,m)){ canonN++; return; } }
  other++; if(other<=20){ printf("non-canonical: C = 0"); for(int i=0;i<m;i++) printf(" %d",Y[i]); printf("  (full sum %ld)\n",s); } }
void dfs(int k,int last,unsigned char *S){
  if(k==m){ leaf(); return; }
  for(int y=last+1;y<M;y++){
    if(k+1<=m-2){ unsigned char T[1<<9]; memcpy(T,S,M); int ok=1;
      for(int r=0;r<M;r++) if(S[r]){ int v=(r+y)%M; if(S[v]){ok=0;break;} T[v]=1; }
      if(!ok) continue; Y[k]=y; dfs(k+1,y,T);
    } else { Y[k]=y; dfs(k+1,y,S); } } }
int main(int argc,char**argv){ n=atoi(argv[1]); m=n-1; M=(1<<(n-1))-1;
  unsigned char S[1<<9]; memset(S,0,sizeof S); S[0]=1; dfs(0,0,S);
  printf("n=%d M=%d: near-perfect anchors %lld = canonical F %lld + canonical N %lld + other %lld\n",n,M,found,canonF,canonN,other); }
