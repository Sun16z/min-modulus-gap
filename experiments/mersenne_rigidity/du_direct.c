// Usage: cc -O2 -o du_direct du_direct.c && ./du_direct n y   (notes §6.47; feasible for n <= 7)
// Independent check of (DU) straight from the definition, no Codex criterion:
// (DU) fails iff some nonzero r in L ∩ Δ has N(r) ⊆ C \ {-y, y}. Such r = (multiset P over C\N, |P| = |N|)
// minus 1_N with ΣP ≡ ΣN mod M. Enumerate N ⊆ C\{±y} nonempty, DP over multisets of size |N| from C\N.
// Also requires nothing else. Counts sets C = {-y,0,y} ⊔ W (W increasing) passing (DU).
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int n,M,w,Y,C[16]; long long cnt;
static int du(void){
  int k=n; // C[0]=-y, C[1]=y, rest = 0 and W
  for(int N=1;N<(1<<(k-2));N++){
    int sz=0, s=0; char inN[16]={0};
    for(int i=0;i<k-2;i++) if(N>>i&1){inN[i+2]=1; sz++; s=(s+C[i+2])%M;}
    // dp[j][t]: can pick multiset of j items from C\N summing to t
    static char dp[16][1<<12]; for(int j=0;j<=sz;j++) memset(dp[j],0,M);
    dp[0][0]=1;
    for(int i=0;i<k;i++){ if(inN[i]) continue;
      for(int j=1;j<=sz;j++) for(int t=0;t<M;t++) if(dp[j-1][t]) dp[j][(t+C[i])%M]=1; } // unbounded: increasing j in-place
    if(dp[sz][s]) return 0;
  }
  return 1;
}
void rec(int k,int lo){ if(k==w){ if(du()) cnt++; return; }
  for(int x=lo;x<M;x++){ if(x==0||x==Y||x==M-Y) continue; C[3+k]=x; rec(k+1,x+1);} }
int main(int a,char**v){ n=atoi(v[1]);Y=atoi(v[2]);M=(1<<(n-1))-1;w=n-3; C[0]=M-Y;C[1]=Y;C[2]=0; rec(0,1); printf("direct n=%d y=%d DU-sets=%lld\n",n,Y,cnt); }
