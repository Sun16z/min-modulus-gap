/*
 * 第七輪紅隊審查驗證程式：r7_redteam_audit.c
 *
 * 1. 編譯指令：
 *    cc -O3 agy_round7/r7_redteam_audit.c -o /tmp/r7_redteam_audit
 *
 * 2. 執行指令：
 *    /tmp/r7_redteam_audit
 *
 * 3. 預期輸出：
 *    === [Audit 1] §6.41 / §6.42 Star-Cycle Order-q Gap & Repair ===
 *    Counterexample A (n=9, m=8, M=255, l=4): x=51 has x2-orbit length 4, ord_+(x)=5 != 2^4-1=15
 *      V = {51, 102, 204, 153}; max anchor-0 fibre on 2^V = 4 (>=4, killed by no-triple-fibres!)
 *    Counterexample B (n=13, m=12, M=4095, l=6): x=195 has x2-orbit length 6, ord_+(x)=21 != 2^6-1=63
 *      {0} U V = {0, 195, 390, 780, 1560, 3120, 2145}: non-0 AP edges = 0 (TRUE STAR AT 0!)
 *      max anchor-0 fibre on 2^V = 4 (>=4, killed by no-triple-fibres!)
 *    Counterexample C (n=23, m=22, M=4194303, l=11 prime!): x=47127 has x2-orbit length 11, ord_+(x)=89 != 2047
 *      {0} U V: non-0 AP edges = 0 (TRUE STAR AT 0!); 2^11=2048 > 3*89=267 => anchor-0 fibre >= 24!
 *    === [Audit 2] §6.42 Star-Cycle Quotient Boundary Case (w in G \ B_G, pi(w) = 0) ===
 *    Example (n=11, m=10, M=1023, l=5, q=31): x=33, B_G=33*{0,1,2,4,8,16}, w=21*33=693 in G \ B_G
 *      B_G U {w} has non-0 AP edges = 0 (still a star at 0!), yet pi(w) = 0 mod (M/31=33)!
 *      Step 2 lift of d = e_w - e_0: J = {33, 132, 528} (size 3 < 5), sum(J) = 693 == w, misses {0, 66}: OK
 *    === [Audit 3] §6.42 Case (b) Lean 23/16 Bound Check (n = 5, 7, 9, 11, 13) ===
 *    n= 5: M=  15, M'=   5, k= 3 | LHS=23*2^2 =    92 > RHS=16*M' =    80 (contradiction OK)
 *    n= 7: M=  63, M'=  21, k= 5 | LHS=23*2^4 =   368 > RHS=16*M' =   336 (contradiction OK)
 *    n= 9: M= 255, M'=  85, k= 7 | LHS=23*2^6 =  1472 > RHS=16*M' =  1360 (contradiction OK)
 *    n=11: M=1023, M'= 341, k= 9 | LHS=23*2^8 =  5888 > RHS=16*M' =  5456 (contradiction OK)
 *    n=13: M=4095, M'=1365, k=11 | LHS=23*2^10= 23552 > RHS=16*M' = 21840 (contradiction OK)
 *    === [Audit 4] Lemma E2 Exhaustive Verification on Type-N Sign Flips (n = 6..11) ===
 *    m= 5 (n= 6): tested  16 Type-N sign sets (eps_*=+1), S-survivors = 0
 *    m= 6 (n= 7): tested  32 Type-N sign sets (eps_*=+1), S-survivors = 0
 *    m= 7 (n= 8): tested  64 Type-N sign sets (eps_*=+1), S-survivors = 0
 *    m= 8 (n= 9): tested 128 Type-N sign sets (eps_*=+1), S-survivors = 0
 *    m= 9 (n=10): tested 256 Type-N sign sets (eps_*=+1), S-survivors = 0
 *    m=10 (n=11): tested 512 Type-N sign sets (eps_*=+1), S-survivors = 0
 */

#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static long gcd_l(long a, long b){ while(b){ long t=a%b; a=b; b=t; } return a; }
static long md_l(long x, long M){ x%=M; return x<0?x+M:x; }

static int count_non0_ap_edges(const long *C, int sz, long M){
  long h = (M + 1) / 2;
  int bad = 0;
  for(int i=0;i<sz;i++) for(int j=i+1;j<sz;j++){
    long yv = md_l((C[i] + C[j]) * h, M);
    int found = -1;
    for(int k=0;k<sz;k++) if(C[k] == yv){ found = k; break; }
    if(found >= 0 && found != i && found != j){
      if(C[i] != 0 && C[j] != 0) bad++;
    }
  }
  return bad;
}

static int max_fibre_on_V(const long *V, int l, long M){
  int cnt_sz = 1 << l;
  long *sums = (long*)malloc(sizeof(long) * cnt_sz);
  for(int u=0; u<cnt_sz; u++){
    long s = 0;
    for(int j=0; j<l; j++) if(u>>j&1) s = (s + V[j]) % M;
    sums[u] = s;
  }
  int maxf = 0;
  for(int u=0; u<cnt_sz; u++){
    int f = 0;
    for(int v=0; v<cnt_sz; v++) if(sums[v] == sums[u]) f++;
    if(f > maxf) maxf = f;
  }
  free(sums);
  return maxf;
}

// Check AP / QUAD / CUBE S-witness for small n <= 11
#define MAXR 65536
static signed char R[MAXR][12];
static unsigned NM[MAXR];
static int nr_g;

static int add_rel(const signed char *v, int n){
  unsigned nm = 0;
  for(int i=0;i<n;i++) if(v[i]<0) nm |= (1u<<i);
  for(int j=0;j<nr_g;j++){
    if(!(nm & NM[j])){
      int anti = 1;
      for(int i=0;i<n;i++) if(v[i] != -R[j][i]){ anti = 0; break; }
      if(!anti) return 1;
    }
  }
  if(nr_g < MAXR){
    memcpy(R[nr_g], v, n);
    NM[nr_g] = nm;
    nr_g++;
  }
  return 0;
}

static int has_s_witness(const int *C, int n, int M){
  nr_g = 0;
  int h = (M + 1) / 2;
  signed char v[12];
  // AP
  for(int i=0;i<n;i++) for(int j=i+1;j<n;j++){
    int yv = (int)(((long)(C[i]+C[j])*h)%M);
    for(int y=0;y<n;y++) if(y!=i && y!=j && C[y]==yv){
      memset(v,0,n); v[y]=2; v[i]=v[j]=-1;
      if(add_rel(v,n)) return 1;
    }
  }
  // QUAD
  for(int a=0;a<n;a++) for(int b=a+1;b<n;b++)
    for(int c=a+1;c<n;c++) if(c!=b)
      for(int d=c+1;d<n;d++) if(d!=b){
        if((C[a]+C[b]-C[c]-C[d])%M == 0){
          memset(v,0,n); v[a]=v[b]=1; v[c]=v[d]=-1;
          if(add_rel(v,n)) return 1;
          for(int t=0;t<n;t++) v[t]=-v[t];
          if(add_rel(v,n)) return 1;
        }
      }
  // CUBE
  int m = n - 1;
  static int head[2048], nxt[2048];
  for(int a=0;a<n;a++){
    int idx[12], k=0;
    for(int i=0;i<n;i++) if(i!=a) idx[k++]=i;
    for(int r=0;r<M;r++) head[r]=-1;
    for(unsigned U=0;U<(1u<<m);U++){
      long s=0;
      for(int j=0;j<m;j++) if(U>>j&1) s += C[idx[j]] - C[a] + M;
      int val = (int)(s % M);
      for(int P=head[val]; P>=0; P=nxt[P]){
        unsigned S = P & ~U, T = U & ~P;
        int ss=__builtin_popcount(S), tt=__builtin_popcount(T);
        if(ss<tt){ unsigned tmp=S; S=T; T=tmp; int ty=ss; ss=tt; tt=ty; }
        memset(v,0,n);
        for(int j=0;j<m;j++){ if(T>>j&1) v[idx[j]]=1; if(S>>j&1) v[idx[j]]=-1; }
        v[a] = ss - tt;
        if(add_rel(v,n)) return 1;
        if(ss - tt <= 1){
          for(int t=0;t<n;t++) v[t]=-v[t];
          if(add_rel(v,n)) return 1;
        }
      }
      nxt[U] = head[val]; head[val] = U;
    }
  }
  return 0;
}

int main(void){
  printf("=== [Audit 1] §6.41 / §6.42 Star-Cycle Order-q Gap & Repair ===\n");
  {
    long M = 255, x = 51;
    long V[4]; V[0]=x; for(int i=1;i<4;i++) V[i]=(2*V[i-1])%M;
    long ord = M / gcd_l(x, M);
    printf("Counterexample A (n=9, m=8, M=255, l=4): x=%ld has x2-orbit length 4, ord_+(x)=%ld != 2^4-1=15\n", x, ord);
    printf("  V = {%ld, %ld, %ld, %ld}; max anchor-0 fibre on 2^V = %d (>=4, killed by no-triple-fibres!)\n",
           V[0], V[1], V[2], V[3], max_fibre_on_V(V, 4, M));
  }
  {
    long M = 4095, x = 195;
    long C[7]; C[0]=0; C[1]=x; for(int i=2;i<=6;i++) C[i]=(2*C[i-1])%M;
    long ord = M / gcd_l(x, M);
    printf("Counterexample B (n=13, m=12, M=4095, l=6): x=%ld has x2-orbit length 6, ord_+(x)=%ld != 2^6-1=63\n", x, ord);
    printf("  {0} U V = {0, %ld, %ld, %ld, %ld, %ld, %ld}: non-0 AP edges = %d (TRUE STAR AT 0!)\n",
           C[1],C[2],C[3],C[4],C[5],C[6], count_non0_ap_edges(C, 7, M));
    printf("  max anchor-0 fibre on 2^V = %d (>=4, killed by no-triple-fibres!)\n",
           max_fibre_on_V(C+1, 6, M));
  }
  {
    long M = (1L<<22) - 1; // 4194303
    long q = 89;
    long x = M / q; // 47127
    long C[12]; C[0]=0; C[1]=x; for(int i=2;i<=11;i++) C[i]=(2*C[i-1])%M;
    long ord = M / gcd_l(x, M);
    printf("Counterexample C (n=23, m=22, M=%ld, l=11 prime!): x=%ld has x2-orbit length 11, ord_+(x)=%ld != 2047\n", M, x, ord);
    printf("  {0} U V: non-0 AP edges = %d (TRUE STAR AT 0!); 2^11=2048 > 3*89=267 => anchor-0 fibre >= %d!\n",
           count_non0_ap_edges(C, 12, M), max_fibre_on_V(C+1, 11, M));
  }

  printf("=== [Audit 2] §6.42 Star-Cycle Quotient Boundary Case (w in G \\ B_G, pi(w) = 0) ===\n");
  {
    long M = 1023, x = 33, w = 21 * x;
    long C[7] = {0, x, 2*x, 4*x, 8*x, 16*x, w};
    int bad = count_non0_ap_edges(C, 7, M);
    long Mp = M / 31;
    printf("Example (n=11, m=10, M=1023, l=5, q=31): x=33, B_G=33*{0,1,2,4,8,16}, w=21*33=%ld in G \\ B_G\n", w);
    printf("  B_G U {w} has non-0 AP edges = %d (still a star at 0!), yet pi(w) = %ld mod (M/31=%ld)!\n", bad, w % Mp, Mp);
    long Jsum = x + 4*x + 16*x;
    printf("  Step 2 lift of d = e_w - e_0: J = {%ld, %ld, %ld} (size 3 < 5), sum(J) = %ld == w, misses {0, %ld}: %s\n",
           x, 4*x, 16*x, Jsum, 2*x, (Jsum == w && bad == 0) ? "OK" : "FAIL");
  }

  printf("=== [Audit 3] §6.42 Case (b) Lean 23/16 Bound Check (n = 5, 7, 9, 11, 13) ===\n");
  for(int n=5; n<=13; n+=2){
    long M = (1L<<(n-1)) - 1;
    long Mp = M / 3;
    int k = n - 2;
    long lhs = 23L * (1L<<(k-1));
    long rhs = 16L * Mp;
    printf("n=%2d: M=%4ld, M'=%4ld, k=%2d | LHS=23*2^%-2d=%6ld > RHS=16*M' = %5ld (%s)\n",
           n, M, Mp, k, k-1, lhs, rhs, (lhs > rhs) ? "contradiction OK" : "FAIL");
  }

  printf("=== [Audit 4] Lemma E2 Exhaustive Verification on Type-N Sign Flips (n = 6..11) ===\n");
  for(int m=5; m<=10; m++){
    int M = (1<<m) - 1;
    int base[12];
    for(int i=0;i<m-1;i++) base[i] = 1<<i;
    base[m-1] = (1<<(m-1)) - 2;
    int tested = 0, surv = 0;
    for(unsigned msk=0; msk<(1u<<(m-1)); msk++){
      int C[12]; C[0] = 0;
      for(int i=0;i<m-1;i++){
        int sg = (msk>>i&1) ? 1 : -1;
        C[i+1] = (int)md_l(sg * base[i], M);
      }
      C[m] = base[m-1];
      int dist = 1;
      for(int i=0;i<=m;i++) for(int j=i+1;j<=m;j++) if(C[i]==C[j]) dist=0;
      if(!dist) continue;
      tested++;
      if(!has_s_witness(C, m+1, M)) surv++;
    }
    printf("m=%2d (n=%2d): tested %3d Type-N sign sets (eps_*=+1), S-survivors = %d\n", m, m+1, tested, surv);
  }
  return 0;
}
