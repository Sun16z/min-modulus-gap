/*
 * 第七輪 B1 攻堅驗證程式（二）：r7_b1_n9_exhaustive.c
 * 使用 256-bit (__uint128_t x 2) O(1) 循環位移位元板與單調前綴剪枝，
 * 窮舉檢驗 n = 6, 7, 8, 9（M = 31, 63, 127, 255）的 S*-困難單一 AP 集合，
 * 並支援 n = 10（M = 511）的隨機前綴抽樣測試。
 *
 * 1. 編譯指令：
 *    cc -O3 agy_round7/r7_b1_n9_exhaustive.c -o /tmp/r7_b1_n9_exhaustive
 *
 * 2. 執行指令：
 *    # 快速驗證 n = 6, 7, 8 與 n = 10 抽樣（約 15 秒）：
 *    /tmp/r7_b1_n9_exhaustive 6 1 && /tmp/r7_b1_n9_exhaustive 7 1 && /tmp/r7_b1_n9_exhaustive 8 1 && /tmp/r7_b1_n9_exhaustive 10 sample 200
 *    # 完整窮舉 n = 9 單位元軌道 v = 1（約 1 分 52 秒，覆蓋 C(252,6) = 3.55e11 組集合）：
 *    /tmp/r7_b1_n9_exhaustive 9 1
 *    # 完整窮舉 n = 9 全部 6 個非三角形因數軌道 v in {1,3,5,15,17,51}（約 11 分鐘）：
 *    /tmp/r7_b1_n9_exhaustive 9 all
 *
 * 3. 預期輸出：
 *    n=6 M=31 v=1: Dinj=2 Dval=2 lp_kill=0 no_par(Dinj)=0 no_par(Dval&!lp)=0 surv_all=0
 *    n=7 M=63 v=1: Dinj=26 Dval=26 lp_kill=0 no_par(Dinj)=0 no_par(Dval&!lp)=0 surv_all=0
 *    n=8 M=127 v=1: Dinj=48 Dval=44 lp_kill=0 no_par(Dinj)=0 no_par(Dval&!lp)=0 surv_all=0
 *    n=10 M=511 sample_runs=200 (50% unseeded, 50% par-seeded): Dinj_found=0 no_par(Dinj)=0 surv_all=0
 *    （對 n = 9 all：）
 *    n=9 M=255 v=1:  Dinj=118   Dval=60    lp_kill=2 no_par(Dinj)=0 no_par(Dval&!lp)=0 surv_all=0
 *    n=9 M=255 v=3:  Dinj=236   Dval=176   lp_kill=0 no_par(Dinj)=0 no_par(Dval&!lp)=0 surv_all=0
 *    n=9 M=255 v=5:  Dinj=0     Dval=0     lp_kill=0 no_par(Dinj)=0 no_par(Dval&!lp)=0 surv_all=0
 *    n=9 M=255 v=15: Dinj=240   Dval=240   lp_kill=0 no_par(Dinj)=0 no_par(Dval&!lp)=0 surv_all=0
 *    n=9 M=255 v=17: Dinj=7616  Dval=4512  lp_kill=0 no_par(Dinj)=0 no_par(Dval&!lp)=0 surv_all=0
 *    n=9 M=255 v=51: Dinj=47232 Dval=23360 lp_kill=0 no_par(Dinj)=0 no_par(Dval&!lp)=0 surv_all=0
 */

#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

typedef unsigned __int128 u128;
typedef struct { u128 lo, hi; } b256;

static int n, M, h;
static int C[14], inC[512];
static int md(long x){ x%=M; return x<0?(int)(x+M):(int)x; }

static inline b256 b_zero(void){ b256 z={0,0}; return z; }
static inline int b_and_nz(b256 a, b256 b){ return ((a.lo & b.lo) | (a.hi & b.hi)) != 0; }
static inline b256 b_or(b256 a, b256 b){ b256 r = {a.lo | b.lo, a.hi | b.hi}; return r; }
static inline void b_set(b256 *a, int p){
  if(p < 128) a->lo |= ((u128)1 << p);
  else a->hi |= ((u128)1 << (p - 128));
}

static inline b256 b_rot(b256 a, int s){
  if(s == 0) return a;
  if(M <= 128){
    u128 mask = (M == 128) ? (~(u128)0) : (((u128)1 << M) - 1);
    u128 x = ((a.lo << s) | (a.lo >> (M - s))) & mask;
    b256 r = {x, 0};
    return r;
  } else {
    int H = M - 128; // 127 for M=255
    u128 hmask = ((u128)1 << H) - 1;
    b256 r;
    if(s < 128){
      u128 lo_up = a.lo << s;
      u128 carry_to_hi = a.lo >> (128 - s);
      u128 hi_up = ((a.hi << s) | carry_to_hi) & hmask;
      u128 wrap_from_hi = a.hi >> (H - s);
      r.lo = lo_up | wrap_from_hi;
      r.hi = hi_up;
    } else if(s == 128){
      r.hi = a.lo & hmask;
      r.lo = (a.lo >> 127) | (a.hi << 1);
    } else {
      b256 mid;
      mid.hi = a.lo & hmask;
      mid.lo = (a.lo >> 127) | (a.hi << 1);
      int s2 = s - 128;
      r.lo = (mid.lo << s2) | (mid.hi >> (H - s2));
      r.hi = ((mid.hi << s2) | (mid.lo >> (128 - s2))) & hmask;
    }
    return r;
  }
}

typedef struct {
  b256 A0[12], U0;
  b256 Av[12], Uv;
  b256 Ay[12], Uy;
} state_t;

static state_t ST[14];

static int has_bad_ap(int k){
  int x = C[k-1];
  for(int i=0;i<k-1;i++){
    int y = inC[md((long)(C[i]+x)*h)];
    if(y>=0 && y<k && y!=i && y!=k-1){
      if(!(i==0 && k-1==1)) return 1;
    }
  }
  int two_x = md(2L*x);
  for(int i=0;i<k-1;i++) for(int j=i+1;j<k-1;j++){
    if(md(C[i]+C[j]) == two_x){
      if(!(i==0 && j==1)) return 1;
    }
  }
  return 0;
}

static int check_0vy_state(const state_t *ns, int k){
  int kd = k - 2, kw = k - 3;
  int v = C[1], y = C[2];
  int mv = md(-v), my = md(-y);

  b256 ge0 = b_zero();
  for(int usz = kd; usz >= 1; usz--){
    ge0 = b_or(ge0, ns->A0[usz]);
    if(b_and_nz(b_rot(ns->A0[usz-1], v), ge0)) return 0;
  }
  b256 gev = b_zero();
  for(int usz = kd; usz >= 1; usz--){
    gev = b_or(gev, ns->Av[usz]);
    if(b_and_nz(b_rot(ns->Av[usz-1], mv), gev)) return 0;
  }
  b256 gey = b_zero();
  for(int vsz = kw; vsz >= 0; vsz--){
    gey = b_or(gey, ns->Ay[vsz]);
    if(b_and_nz(b_rot(ns->Ay[vsz], y), gey)) return 0;
    if(b_and_nz(b_rot(ns->Ay[vsz], my), gey)) return 0;
  }
  return 1;
}

static int prefix_D_inj_bits(int k){
  for(int a=3;a<k;a++){
    b256 u = b_zero(); b_set(&u, 0);
    for(int i=2;i<k;i++) if(i!=a){
      int d = md(C[i] - C[a]);
      b256 r = b_rot(u, d);
      if(b_and_nz(u, r)) return 0;
      u = b_or(u, r);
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

static int D_is_valid(int k){
  int D[14], kd=0;
  for(int i=2;i<k;i++) D[kd++]=C[i];
  long Q=0; for(int i=0;i<kd;i++) Q+=D[i];
  return D_valid_rec(D, kd, 0, kd, -Q, 1);
}

static int check_lemmaP_kill(void){
  int W[14], nw=0;
  for(int i=3;i<n;i++) W[nw++]=C[i];
  int target = C[1];
  int ulist_mask[512][32], ulist_cnt[512]={0};
  for(unsigned U=0;U<(1u<<nw);U++){
    long s=0;
    for(int j=0;j<nw;j++) if(U>>j&1) s+=W[j]-C[2];
    int v=md(s);
    if(ulist_cnt[v]<32) ulist_mask[v][ulist_cnt[v]++]=U;
  }
  for(int val=0;val<M;val++) if(ulist_cnt[val]){
    int val2 = md(val + target);
    if(ulist_cnt[val2]){
      for(int a=0;a<ulist_cnt[val2];a++) for(int b=0;b<ulist_cnt[val];b++){
        unsigned U=ulist_mask[val2][a], V=ulist_mask[val][b];
        if(!(U&V) && __builtin_popcount(U)!=__builtin_popcount(V)) return 1;
      }
    }
  }
  return 0;
}

static int head[512], nxt[1<<12];
static int anchor_kills_generic(int k, int a){
  unsigned edge = (1u<<0)|(1u<<1);
  int m=k-1, idx[14], q=0;
  for(int i=0;i<k;i++) if(i!=a) idx[q++]=i;
  for(int r=0;r<M;r++) head[r]=-1;
  for(unsigned U=0;U<(1u<<m);U++){
    long s=0;
    for(int j=0;j<m;j++) if(U>>j&1) s+=C[idx[j]]-C[a];
    int val=md(s);
    for(int P=head[val];P>=0;P=nxt[P]){
      unsigned S=P&~U, T=U&~P;
      int ss=__builtin_popcount(S), tt=__builtin_popcount(T);
      if(ss<tt){unsigned x=S;S=T;T=x;int y=ss;ss=tt;tt=y;}
      unsigned NS=0, NT=0;
      for(int j=0;j<m;j++){ if(S>>j&1) NS|=1u<<idx[j]; if(T>>j&1) NT|=1u<<idx[j]; }
      if(!(NS&edge)) return 1;
      if(ss-tt<=1){
        unsigned NN=NT|(ss-tt==1?(1u<<a):0);
        if(!(NN&edge)) return 1;
      }
    }
    nxt[U]=head[val]; head[val]=U;
  }
  return 0;
}

static long long tot_Dinj, tot_Dval, tot_lp_kill, tot_no_par_Dinj, tot_no_par_Dval, tot_surv_all;

static void rec(int k, int last){
  if(k==n){
    tot_Dinj++;
    int lp = check_lemmaP_kill();
    if(lp) tot_lp_kill++;
    int dval = D_is_valid(n);
    if(dval) tot_Dval++;
    int np=0;
    for(int i=3;i<n;i++){
      int j=inC[md(C[i]+C[1])];
      if(j>=3) np++;
    }
    if(np==0){
      tot_no_par_Dinj++;
      if(dval && !lp) tot_no_par_Dval++;
    }
    int kw=0;
    for(int a=3;a<n;a++) if(anchor_kills_generic(n, a)){ kw=1; break; }
    if(!kw) tot_surv_all++;
    return;
  }

  const state_t *ps = &ST[k];
  state_t *ns = &ST[k+1];
  int kd_prev = k - 2, kw_prev = k - 3;

  for(int x=last+1;x<M;x++){
    if(inC[x]>=0) continue;
    C[k]=x; inC[x]=k;
    if(has_bad_ap(k+1)){ inC[x]=-1; continue; }

    b256 r0 = b_rot(ps->U0, x);
    if(b_and_nz(ps->U0, r0)){ inC[x]=-1; continue; }
    int xv = md(x - C[1]);
    b256 rv = b_rot(ps->Uv, xv);
    if(b_and_nz(ps->Uv, rv)){ inC[x]=-1; continue; }
    int xy = md(x - C[2]);
    b256 ry = b_rot(ps->Uy, xy);
    if(b_and_nz(ps->Uy, ry)){ inC[x]=-1; continue; }

    ns->U0 = b_or(ps->U0, r0);
    ns->Uv = b_or(ps->Uv, rv);
    ns->Uy = b_or(ps->Uy, ry);

    ns->A0[0] = ps->A0[0];
    ns->Av[0] = ps->Av[0];
    for(int s=1;s<=kd_prev;s++){
      ns->A0[s] = b_or(ps->A0[s], b_rot(ps->A0[s-1], x));
      ns->Av[s] = b_or(ps->Av[s], b_rot(ps->Av[s-1], xv));
    }
    ns->A0[kd_prev+1] = b_rot(ps->A0[kd_prev], x);
    ns->Av[kd_prev+1] = b_rot(ps->Av[kd_prev], xv);

    ns->Ay[0] = ps->Ay[0];
    for(int s=1;s<=kw_prev;s++)
      ns->Ay[s] = b_or(ps->Ay[s], b_rot(ps->Ay[s-1], xy));
    ns->Ay[kw_prev+1] = b_rot(ps->Ay[kw_prev], xy);

    if(check_0vy_state(ns, k+1) && prefix_D_inj_bits(k+1)){
      rec(k+1, x);
    }
    inC[x]=-1;
  }
}

static void run_exact_orbit(int v){
  tot_Dinj = tot_Dval = tot_lp_kill = tot_no_par_Dinj = tot_no_par_Dval = tot_surv_all = 0;
  for(int i=0;i<M;i++) inC[i]=-1;
  C[0]=0; inC[0]=0;
  C[1]=v; inC[v]=1;
  int y = md((long)v*h);
  C[2]=y; inC[y]=2;
  if(has_bad_ap(3)) return;

  memset(&ST[3], 0, sizeof(state_t));
  b_set(&ST[3].A0[0], 0); b_set(&ST[3].A0[1], y);
  ST[3].U0 = b_or(ST[3].A0[0], ST[3].A0[1]);
  int yv = md(y - v);
  b_set(&ST[3].Av[0], 0); b_set(&ST[3].Av[1], yv);
  ST[3].Uv = b_or(ST[3].Av[0], ST[3].Av[1]);
  b_set(&ST[3].Ay[0], 0);
  ST[3].Uy = ST[3].Ay[0];

  if(check_0vy_state(&ST[3], 3)) rec(3, 0);
  printf("n=%d M=%d v=%d: Dinj=%lld Dval=%lld lp_kill=%lld no_par(Dinj)=%lld no_par(Dval&!lp)=%lld surv_all=%lld\n",
         n, M, v, tot_Dinj, tot_Dval, tot_lp_kill, tot_no_par_Dinj, tot_no_par_Dval, tot_surv_all);
  fflush(stdout);
}

// Generic n = 10 (M = 511) random prefix-guided sampler
static unsigned long long rng_s = 0x9E3779B97F4A7C15ULL;
static unsigned long long rng_next(void){ rng_s^=rng_s<<13; rng_s^=rng_s>>7; rng_s^=rng_s<<17; return rng_s; }

static int generic_D_inj(int k){
  static int st_arr[512], st_id = 0;
  int kd = k - 2, m = kd - 1;
  for(int a=2;a<k;a++){
    st_id++;
    int idx[14], q=0;
    for(int i=2;i<k;i++) if(i!=a) idx[q++]=C[i];
    for(unsigned U=0;U<(1u<<m);U++){
      long s=0;
      for(int j=0;j<m;j++) if(U>>j&1) s+=idx[j]-C[a];
      int v=md(s);
      if(st_arr[v]==st_id) return 0;
      st_arr[v]=st_id;
    }
  }
  return 1;
}

static long long n10_found, n10_nopar, n10_surv, n10_nodes;

static void dfs_n10_sample(int k, int node_budget){
  if(n10_nodes >= node_budget) return;
  n10_nodes++;
  if(k == n){
    n10_found++;
    int np=0;
    for(int i=3;i<n;i++) if(inC[md(C[i]+1)]>=3) np++;
    if(np==0) n10_nopar++;
    int kw=0;
    for(int a=3;a<n;a++) if(anchor_kills_generic(n, a)){ kw=1; break; }
    if(!kw) n10_surv++;
    return;
  }
  int cand[512], nc=0;
  for(int x=2;x<M;x++) if(inC[x]<0) cand[nc++]=x;
  for(int i=nc-1;i>0;i--){ int j=rng_next()%(i+1); int tmp=cand[i]; cand[i]=cand[j]; cand[j]=tmp; }
  int branch_cap = (k <= 5) ? 4 : (k <= 7 ? 12 : nc);
  int tried = 0;
  for(int i=0;i<nc && tried<branch_cap && n10_nodes<node_budget;i++){
    int x = cand[i];
    C[k]=x; inC[x]=k;
    if(!has_bad_ap(k+1) &&
       !anchor_kills_generic(k+1, 0) &&
       !anchor_kills_generic(k+1, 1) &&
       !anchor_kills_generic(k+1, 2) &&
       generic_D_inj(k+1)){
      tried++;
      dfs_n10_sample(k+1, node_budget);
    }
    inC[x]=-1;
  }
}

static void run_n10_sample(int trials){
  n10_found = n10_nopar = n10_surv = 0;
  for(int t=0;t<trials;t++){
    for(int i=0;i<M;i++) inC[i]=-1;
    C[0]=0; inC[0]=0; C[1]=1; inC[1]=1; C[2]=h; inC[h]=2;
    n10_nodes = 0;
    // Half unseeded (testing whether ANY no-parallel-pair set appears!), half parallel-pair seeded {w, w+1}
    if(t % 2 == 1){
      int w = 3 + rng_next()%(M-6);
      if(w!=h && w+1!=h){
        C[3]=w; inC[w]=3; C[4]=w+1; inC[w+1]=4;
        if(!has_bad_ap(5) && !anchor_kills_generic(5,0) && !anchor_kills_generic(5,1) &&
           !anchor_kills_generic(5,2) && generic_D_inj(5)){
          dfs_n10_sample(5, 400);
        }
      }
    } else {
      dfs_n10_sample(3, 600);
    }
  }
  printf("n=%d M=%d sample_runs=%d (50%% unseeded, 50%% par-seeded): Dinj_found=%lld no_par(Dinj)=%lld surv_all=%lld\n",
         n, M, trials, n10_found, n10_nopar, n10_surv);
}

int main(int argc, char **argv){
  if(argc < 3){ fprintf(stderr, "Usage: %s <n> <v|all|sample> [trials]\n", argv[0]); return 1; }
  n = atoi(argv[1]); M = (1<<(n-1)) - 1; h = (M + 1) / 2;
  if(strcmp(argv[2], "sample") == 0){
    int tr = argc > 3 ? atoi(argv[3]) : 2000;
    run_n10_sample(tr);
    return 0;
  }
  // Self-test b_rot for M <= 255
  for(int p=0;p<M;p++) for(int s=0;s<M;s++){
    b256 x=b_zero(), ex=b_zero(); b_set(&x, p); b_set(&ex, (p+s)%M);
    b256 got=b_rot(x, s);
    if(got.lo!=ex.lo || got.hi!=ex.hi){ fprintf(stderr, "b_rot self-test failed\n"); return 1; }
  }
  if(strcmp(argv[2], "all") == 0 && n == 9){
    int vs[6] = {1, 3, 5, 15, 17, 51};
    for(int i=0;i<6;i++) run_exact_orbit(vs[i]);
  } else {
    run_exact_orbit(atoi(argv[2]));
  }
  return 0;
}
