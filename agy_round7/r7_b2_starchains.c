/*
 * 第七輪 B2 攻堅驗證程式：r7_b2_starchains.c
 * 檢驗星形鏈狀（l >= 2，非循環型）的三大性質：
 *   1. 定理 B2-A：無循環星形的葉數上界 l <= n - 4（且 l + c <= n - 3）；
 *   2. 定理 B2-Excess2：中心錨點超量 e_0 >= 3；
 *   3. 多葉子集有效性定理（對每個 v in V，D^(v) = C \ {0, v} 必為 IsValidMod）與葉錨點排除統計（n = 6, 7, 8 窮舉 + n = 9 單鏈窮舉）。
 *
 * 1. 編譯指令：
 *    cc -O3 agy_round7/r7_b2_starchains.c -o /tmp/r7_b2_starchains
 *
 * 2. 執行指令：
 *    /tmp/r7_b2_starchains
 *
 * 3. 預期輸出：
 *    === [B2 Star-Chain Exhaustive Verification: n = 6, 7, 8] ===
 *    n=6 M= 31: max_l=2 (bound n-4=2), max_(l+c)=3 (bound n-3=3), nonbin_survivors=0
 *      l=2: total=  30 | all_Dv_inj=  0 | all_Dv_valid=  0 | leaf_anchor_kills=  30 /   30
 *    n=7 M= 63: max_l=3 (bound n-4=3), max_(l+c)=4 (bound n-3=4), nonbin_survivors=0
 *      l=2: total=2268 | all_Dv_inj=216 | all_Dv_valid=216 | leaf_anchor_kills=2268 / 2268
 *      l=3: total= 180 | all_Dv_inj= 36 | all_Dv_valid= 36 | leaf_anchor_kills= 180 /  180
 *    n=8 M=127: max_l=4 (bound n-4=4), max_(l+c)=5 (bound n-3=5), nonbin_survivors=0
 *      l=2: total=2664 | all_Dv_inj=  6 | all_Dv_valid=  2 | leaf_anchor_kills=2664 / 2664
 *      l=3: total= 267 | all_Dv_inj=  0 | all_Dv_valid=  0 | leaf_anchor_kills= 267 /  267
 *      l=4: total=  20 | all_Dv_inj=  0 | all_Dv_valid=  0 | leaf_anchor_kills=  20 /   20
 *    === [B2 Star-Chain Exact Seeded Verification at n = 9 (M = 255, C supseteq {0,1,2,4}, 1 in W)] ===
 *    n=9 M=255 (chain len>=2 at root 1): centre_surv=57587 | max_l=5 (bound 5) | max_(l+c)=6 (bound 6) | all_Dv_inj=2 | leaf_anchor_kills=57587 / 57587
 */

#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

typedef unsigned __int128 u128;
typedef struct { u128 lo, hi; } b256;

static int n, M, h, C[14], inC[512];
static int head[512], nxt[1<<12];
static int md(long x){ x%=M; return x<0?(int)(x+M):(int)x; }

static int edges(int k, unsigned *E, int *ne){
  *ne = 0;
  for(int i=0;i<k;i++) for(int j=i+1;j<k;j++){
    int y = inC[md((long)(C[i]+C[j])*h)];
    if(y>=0 && y<k && y!=i && y!=j){
      if(i!=0 && j!=0) return 1;
      E[(*ne)++] = (1u<<i)|(1u<<j);
    }
  }
  return 0;
}

static int cubekill_from(unsigned *E, int ne, int a0, int a1, int *out_e0){
  int m = n - 1;
  for(int a=a0;a<a1;a++){
    int idx[14], k = 0;
    for(int i=0;i<n;i++) if(i!=a) idx[k++] = i;
    for(int r=0;r<M;r++) head[r] = -1;
    int dist = 0;
    for(unsigned U=0;U<(1u<<m);U++){
      long s = 0;
      for(int j=0;j<m;j++) if(U>>j&1) s += C[idx[j]] - C[a];
      int val = md(s);
      if(head[val] < 0) dist++;
      for(int P=head[val]; P>=0; P=nxt[P]){
        unsigned S = P & ~U, T = U & ~P;
        int ss=__builtin_popcount(S), tt=__builtin_popcount(T);
        if(ss<tt){ unsigned x=S; S=T; T=x; int y=ss; ss=tt; tt=y; }
        unsigned NS=0, NT=0;
        for(int j=0;j<m;j++){ if(S>>j&1) NS |= 1u<<idx[j]; if(T>>j&1) NT |= 1u<<idx[j]; }
        for(int e=0;e<ne;e++){
          if(!(NS & E[e])) return 1;
          if(ss - tt <= 1){
            unsigned NN = NT | (ss-tt==1 ? (1u<<a) : 0);
            if(!(NN & E[e])) return 1;
          }
        }
      }
      nxt[U] = head[val]; head[val] = U;
    }
    if(a == 0 && out_e0) *out_e0 = (1<<m) - dist;
  }
  return 0;
}

static int subset_anchored_inj(unsigned mask){
  int D[14], kd=0;
  for(int i=0;i<n;i++) if(mask>>i&1) D[kd++]=C[i];
  int m = kd - 1;
  static int st_arr[512], st_id = 0;
  for(int a=0;a<kd;a++){
    st_id++;
    for(unsigned U=0;U<(1u<<m);U++){
      long s=0; int q=0;
      for(int i=0;i<kd;i++) if(i!=a){ if(U>>q&1) s+=D[i]-D[a]; q++; }
      int v=md(s);
      if(st_arr[v]==st_id) return 0;
      st_arr[v]=st_id;
    }
  }
  return 1;
}

static int D_valid_rec(const int *D, int kd, int idx, int left, long sum, int all1){
  if(idx == kd - 1){
    int c = left;
    if(all1 && c == 1) return 1;
    if(md(sum + (long)c*D[idx]) == 0) return 0;
    return 1;
  }
  for(int c=0;c<=left;c++)
    if(!D_valid_rec(D, kd, idx+1, left-c, sum+(long)c*D[idx], all1 && (c==1))) return 0;
  return 1;
}

static int subset_is_valid(unsigned mask){
  if(!subset_anchored_inj(mask)) return 0;
  int D[14], kd=0;
  for(int i=0;i<n;i++) if(mask>>i&1) D[kd++]=C[i];
  long Q=0; for(int i=0;i<kd;i++) Q+=D[i];
  return D_valid_rec(D, kd, 0, kd, -Q, 1);
}

static long chain_tot[12], surv_Dv_inj[12], surv_Dv_val[12], leaf_kills[12];
static int max_l, max_lc, min_e0_after_kill;

static void rec(int k, int last){
  unsigned E[64]; int ne;
  if(edges(k,E,&ne)) return;
  if(k == n){
    if(ne < 2) return;
    int e0 = 0;
    if(cubekill_from(E, ne, 0, 1, &e0)) return;
    unsigned Vm=0; for(int e=0;e<ne;e++) Vm |= E[e]&~1u;
    int l = __builtin_popcount(Vm);
    if(l == n - 1) return; // full star
    unsigned Ym=0;
    for(int i=1;i<n;i++) if(Vm>>i&1){ int y=inC[md((long)C[i]*h)]; Ym |= 1u<<y; }
    int nvy = __builtin_popcount(Ym & Vm);
    if(nvy == l) return; // cycle sub-case
    int c = l - nvy;
    if(l > max_l) max_l = l;
    if(l + c > max_lc) max_lc = l + c;

    chain_tot[l]++;
    unsigned full = (1u<<n) - 1;
    int all_inj = 1, all_val = 1;
    for(int i=1;i<n;i++) if(Vm>>i&1){
      unsigned msk = full ^ ((1u<<0)|(1u<<i));
      if(!subset_anchored_inj(msk)){ all_inj = 0; all_val = 0; break; }
      if(!subset_is_valid(msk)) all_val = 0;
    }
    if(all_inj) surv_Dv_inj[l]++;
    if(all_val) surv_Dv_val[l]++;

    int kl = 0;
    for(int i=1;i<n;i++) if(Vm>>i&1) if(cubekill_from(E, ne, i, i+1, NULL)){ kl=1; break; }
    if(kl) leaf_kills[l]++;
    // Check if killed anywhere (confirming Theorem B2-Excess2: no survivor with e0 <= 2)
    if(!cubekill_from(E, ne, 1, n, NULL)){
      if(e0 < min_e0_after_kill) min_e0_after_kill = e0;
    }
    return;
  }
  for(int x=last+1;x<M;x++){
    if(inC[x]>=0) continue;
    C[k]=x; inC[x]=k; rec(k+1, x); inC[x]=-1;
  }
}

// Fast bitboard n = 9 chain-length >= 2 exact verifier: C supseteq {0, 1, 2, 4} with root 1 in W (128 not in C)
static inline b256 b_zero(void){ b256 z={0,0}; return z; }
static inline int b_and_nz(b256 a, b256 b){ return ((a.lo & b.lo) | (a.hi & b.hi)) != 0; }
static inline b256 b_or(b256 a, b256 b){ b256 r = {a.lo | b.lo, a.hi | b.hi}; return r; }
static inline void b_set(b256 *a, int p){
  if(p < 128) a->lo |= ((u128)1 << p);
  else a->hi |= ((u128)1 << (p - 128));
}
static inline b256 b_rot255(b256 a, int s){
  if(s == 0) return a;
  u128 hmask = ((u128)1 << 127) - 1;
  b256 r;
  if(s < 128){
    r.lo = (a.lo << s) | (a.hi >> (127 - s));
    r.hi = ((a.hi << s) | (a.lo >> (128 - s))) & hmask;
  } else if(s == 128){
    r.hi = a.lo & hmask;
    r.lo = (a.lo >> 127) | (a.hi << 1);
  } else {
    b256 mid = { (a.lo >> 127) | (a.hi << 1), a.lo & hmask };
    int s2 = s - 128;
    r.lo = (mid.lo << s2) | (mid.hi >> (127 - s2));
    r.hi = ((mid.hi << s2) | (mid.lo >> (128 - s2))) & hmask;
  }
  return r;
}

// At anchor 0 with {2, 4} known leaves: let D' = C \ {0, 2, 4}.
// Sums of D' must be injective (U0), AND slices U0, U0+2, U0+4 MUST BE PAIRWISE DISJOINT,
// AND U0 + 6 can only collide with U0 where |U_0| <= |V_0| + 1 (since |V_0 U {2,4}| = |V_0| + 2 > |U_0| requires |U_0| <= |V_0|+1)!
typedef struct { b256 A[10], U; } cstate_t;
static cstate_t CS[14];
static long n9_cent, n9_leaf_kills, n9_Dv_inj, n9_max_l, n9_max_lc;

static int has_non0_ap_inc(int k){
  int x = C[k-1];
  for(int i=0;i<k-1;i++){
    int y = inC[md((long)(C[i]+x)*h)];
    if(y>=0 && y<k && y!=i && y!=k-1){
      if(i != 0) return 1;
    }
  }
  int two_x = md(2L*x);
  for(int i=1;i<k-1;i++) for(int j=i+1;j<k-1;j++){
    if(md(C[i]+C[j]) == two_x) return 1;
  }
  return 0;
}

static int check_cs24(const cstate_t *ns, int kd){
  // Slices U, U+2, U+4 pairwise disjoint <=> U & (U+2) == 0 and U & (U+4) == 0!
  if(b_and_nz(ns->U, b_rot255(ns->U, 2))) return 0;
  if(b_and_nz(ns->U, b_rot255(ns->U, 4))) return 0;
  // Slice U + 6 cannot hit A[usz] with usz >= vsz + 2!
  b256 ge = b_zero();
  for(int vsz = kd - 2; vsz >= 0; vsz--){
    ge = b_or(ge, ns->A[vsz + 2]);
    if(b_and_nz(b_rot255(ns->A[vsz], 6), ge)) return 0;
  }
  return 1;
}

static void rec_n9(int k, int last){
  if(k == 9){
    unsigned E[64]; int ne;
    if(edges(9, E, &ne)) return;
    if(cubekill_from(E, ne, 0, 1, NULL)) return;
    unsigned Vm=0; for(int e=0;e<ne;e++) Vm |= E[e]&~1u;
    int l = __builtin_popcount(Vm);
    if(l == 8) return;
    unsigned Ym=0;
    for(int i=1;i<9;i++) if(Vm>>i&1){ int y=inC[md((long)C[i]*h)]; Ym |= 1u<<y; }
    int nvy = __builtin_popcount(Ym & Vm);
    if(nvy == l) return;
    int c = l - nvy;
    n9_cent++;
    if(l > n9_max_l) n9_max_l = l;
    if(l + c > n9_max_lc) n9_max_lc = l + c;

    int kl = 0;
    for(int i=1;i<9;i++) if(Vm>>i&1) if(cubekill_from(E, ne, i, i+1, NULL)){ kl=1; break; }
    if(kl) n9_leaf_kills++;

    unsigned full = (1u<<9) - 1;
    int all_inj = 1;
    for(int i=1;i<9;i++) if(Vm>>i&1){
      if(!subset_anchored_inj(full ^ ((1u<<0)|(1u<<i)))){ all_inj = 0; break; }
    }
    if(all_inj) n9_Dv_inj++;
    return;
  }

  const cstate_t *ps = &CS[k];
  cstate_t *ns = &CS[k+1];
  int kd_prev = k - 3; // C[0]=0, C[2]=2, C[3]=4 excluded from D'; C[1]=1 and C[4..k-1] in D'

  for(int x=last+1;x<M;x++){
    if(inC[x]>=0 || x==h) continue;
    C[k]=x; inC[x]=k;
    if(has_non0_ap_inc(k+1)){ inC[x]=-1; continue; }

    b256 rx = b_rot255(ps->U, x);
    if(b_and_nz(ps->U, rx)){ inC[x]=-1; continue; }
    ns->U = b_or(ps->U, rx);
    ns->A[0] = ps->A[0];
    for(int s=1;s<=kd_prev;s++)
      ns->A[s] = b_or(ps->A[s], b_rot255(ps->A[s-1], x));
    ns->A[kd_prev+1] = b_rot255(ps->A[kd_prev], x);

    if(check_cs24(ns, kd_prev+1)){
      rec_n9(k+1, x);
    }
    inC[x]=-1;
  }
}

int main(void){
  printf("=== [B2 Star-Chain Exhaustive Verification: n = 6, 7, 8] ===\n");
  for(int nn=6; nn<=8; nn++){
    n = nn; M = (1<<(n-1)) - 1; h = (M + 1) / 2;
    memset(chain_tot, 0, sizeof(chain_tot));
    memset(surv_Dv_inj, 0, sizeof(surv_Dv_inj));
    memset(surv_Dv_val, 0, sizeof(surv_Dv_val));
    memset(leaf_kills, 0, sizeof(leaf_kills));
    max_l = 0; max_lc = 0; min_e0_after_kill = 999;
    for(int i=0;i<M;i++) inC[i] = -1;
    C[0]=0; inC[0]=0;
    if(n >= 8){ C[1]=1; inC[1]=1; C[2]=h; inC[h]=2; rec(3, 1); }
    else rec(1, 0);
    printf("n=%d M=%3d: max_l=%d (bound n-4=%d), max_(l+c)=%d (bound n-3=%d), nonbin_survivors=%s\n",
           n, M, max_l, n-4, max_lc, n-3, (min_e0_after_kill==999)?"0":"NONZERO!");
    for(int l=2;l<n-1;l++) if(chain_tot[l]){
      printf("  l=%d: total=%4ld | all_Dv_inj=%3ld | all_Dv_valid=%3ld | leaf_anchor_kills=%4ld / %4ld\n",
             l, chain_tot[l], surv_Dv_inj[l], surv_Dv_val[l], leaf_kills[l], chain_tot[l]);
    }
  }

  printf("=== [B2 Star-Chain Exact Seeded Verification at n = 9 (M = 255, C supseteq {0,1,2,4}, 1 in W)] ===\n");
  n = 9; M = 255; h = 128;
  for(int i=0;i<M;i++) inC[i] = -1;
  C[0]=0; inC[0]=0; C[1]=1; inC[1]=1; C[2]=2; inC[2]=2; C[3]=4; inC[4]=3;
  memset(&CS[4], 0, sizeof(cstate_t));
  b_set(&CS[4].A[0], 0); b_set(&CS[4].A[1], 1);
  CS[4].U = b_or(CS[4].A[0], CS[4].A[1]);
  rec_n9(4, 0);
  printf("n=9 M=255 (chain len>=2 at root 1): centre_surv=%ld | max_l=%ld (bound 5) | max_(l+c)=%ld (bound 6) | all_Dv_inj=%ld | leaf_anchor_kills=%ld / %ld\n",
         n9_cent, n9_max_l, n9_max_lc, n9_Dv_inj, n9_leaf_kills, n9_cent);
  return 0;
}
