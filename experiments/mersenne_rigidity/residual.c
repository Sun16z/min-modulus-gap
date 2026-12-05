// Residual sets for (B): n-sets C of Z/M (M = 2^(n-1)-1 by default) such that at EVERY anchor c the
// anchored cube {sum_{i in U}(x_i - c)} has only full / near-full collisions.  Such a collision is
// F_c: sum_{x != c}(x - c) = 0, or N_{c,j}: sum_{x != c, x_j}(x - c) = 0.  Anchor 0 is fixed (translate),
// Y = C \ {0} is built by DFS; subsets of fewer than m-1 elements of Y must have distinct sums.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int n, m, M; int Y[16]; long long found, nodes; int C[16];
unsigned char sums[1<<15]; int first[1<<16];
int anchorOK(int a){
  int idx[16], k=0; for(int i=0;i<n;i++) if(i!=a) idx[k++]=i;
  for(int r=0;r<M;r++) first[r]=-1;
  for(unsigned U=0;U<(1u<<m);U++){ long s=0; for(int j=0;j<m;j++) if(U>>j&1) s+=C[idx[j]]-C[a]; int v=((s%M)+M)%M;
    if(first[v]<0){ first[v]=U; continue; }
    unsigned P=first[v], S=P&~U, T=U&~P; int ss=__builtin_popcount(S), tt=__builtin_popcount(T);
    if(ss<tt){ unsigned x=S; S=T; T=x; int y=ss; ss=tt; tt=y; }
    if(!(T==0 && ss>=m-1)) return 0; }
  return 1; }
void leaf(void){ C[0]=0; for(int i=0;i<m;i++) C[i+1]=Y[i];
  for(int a=0;a<n;a++) if(!anchorOK(a)) return;
  found++; if(found<=40){ printf("C ="); for(int i=0;i<n;i++) printf(" %d",C[i]);
    // anchor types
    printf("   types:"); for(int a=0;a<n;a++){ long s=0; for(int i=0;i<n;i++) s+=C[i]-C[a]; s=((s%M)+M)%M;
      if(s==0) printf(" F"); else { int j=-1; for(int i=0;i<n;i++) if(i!=a && C[i]-C[a]>=0? (C[i]-C[a])%M==s : ((C[i]-C[a])%M+M)%M==s) j=i; printf(" N%d",j);} }
    printf("\n"); } }
// cnt = number of subset sums recorded (only maintained while k <= m-2)
void dfs(int k,int last,unsigned char *S){
  nodes++;
  if(k==m){ leaf(); return; }
  for(int y=last+1;y<M;y++){
    if(k+1<=m-2){ // all 2^(k+1) subset sums distinct
      unsigned char T[1<<9]; memcpy(T,S,M); int ok=1;
      for(int r=0;r<M;r++) if(S[r]){ int v=(r+y)%M; if(S[v]){ok=0;break;} T[v]=1; }
      if(!ok) continue; Y[k]=y; dfs(k+1,y,T);
    } else { Y[k]=y; dfs(k+1,y,S); }
  } }
int main(int argc,char**argv){ n=atoi(argv[1]); m=n-1; M=(argc>2)?atoi(argv[2]):(1<<(n-1))-1;
  unsigned char S[1<<9]; memset(S,0,sizeof S); S[0]=1; dfs(0,0,S);
  printf("n=%d M=%d: residual sets with anchor 0 at a fixed element (each set counted once per element... as ordered by Y) = %lld, nodes %lld\n",n,M,found,nodes); }
