/*
 * 第七輪 B3 攻堅驗證程式：r7_b3_case_c_d_global.c
 * 檢驗三項 B3 核心結果：
 *   1. 情形 (c)（無 AP、恰有一條 QUAD）：n = 6, 7, 8 完整窮舉（證明 n = 8 的 56,056,096 組 100% 直接被 QUAD x CUBE 排除，OPEN_CASE_C = 0）
 *      ＋ n = 9, 10 的 P6 種子對抗抽樣；並驗證雙子集有效性定理（D1 = C\{a,d}, D2 = C\{x,y} 皆必為 IsValidMod）。
 *   2. 群環 Z[Z/M] 與傅立葉 Parseval 恆等式：逐錨點精確驗算 Σ_{χ≠1} Π_{x≠a} |1 + χ(x - a)|^2 = 2*M*e_a - (M + 1)。
 *   3. 情形 (d)（無 AP、無 QUAD = Sidon 集）：n = 6, 7 完整窮舉 ＋ n = 8..13 Sidon / 貪婪 B_3 / 多項式 Sidon 集測試單錨點引理 OB 排除率。
 *
 * 1. 編譯指令：
 *    cc -O3 agy_round7/r7_b3_case_c_d_global.c -lm -o /tmp/r7_b3_case_c_d_global
 *
 * 2. 執行指令：
 *    # 快速模式（n = 6, 7 窮舉 + Parseval 驗算 + n = 8..13 情形 (c)/(d) 對抗抽樣，約 5 秒）：
 *    /tmp/r7_b3_case_c_d_global fast
 *    # 完整模式（含 n = 8 情形 (c) 全部 56,056,096 組完整窮舉，約 1 分 15 秒）：
 *    /tmp/r7_b3_case_c_d_global full
 *
 * 3. 預期輸出：
 *    === [Part 1] Case (c) Single-QUAD Verification ===
 *    n=6 M= 31 (EXHAUSTIVE): exact-1-QUAD=3060 | QUADxCUBE_kills=2880 | no_QUAD_wit=180 | P6=180 | OPEN_CASE_C=0 | both_D_inj=1800
 *    n=7 M= 63 (EXHAUSTIVE): exact-1-QUAD=2861166 | QUADxCUBE_kills=2860914 | no_QUAD_wit=252 | P6=252 | OPEN_CASE_C=0 | both_D_inj=387282
 *    （full 模式多一行：n=8 M=127 (EXHAUSTIVE): exact-1-QUAD=56056096 | QUADxCUBE_kills=56056096 | no_QUAD_wit=0 | P6=0 | OPEN_CASE_C=0 | both_D_inj=129712）
 *    n=9 M=255 (SAMPLED 1914 valid 1-QUAD, 50% P6-seeded): QUADxCUBE_kills=1914 | P6=0 | OPEN_CASE_C=0
 *    n=10 M=511 (SAMPLED 973 valid 1-QUAD, 50% P6-seeded): QUADxCUBE_kills=973 | P6=0 | OPEN_CASE_C=0
 *    === [Part 2] Group-Ring / Parseval Cosine-Product Excess Identity Check ===
 *      n=6 M=31 Binary {0,1,2,4,8,16}     : max_fibre=2, min_e_a=1, max|Parseval_LHS - (2Me_a - M - 1)| = 4.04e-12
 *      n=6 M=31 Case(d) {0,1,3,8,12,18}   : max_fibre=2, min_e_a=5, max|Parseval_LHS - (2Me_a - M - 1)| = 1.08e-12
 *      n=6 M=31 1-AP Hard {0,1,16,3,26,27}: max_fibre=3, min_e_a=6, max|Parseval_LHS - (2Me_a - M - 1)| = 1.24e+02
 *    === [Part 3] Case (d) Sidon & Greedy-B3 Single-Anchor Lemma OB Verification ===
 *      n= 6 M=  31 (EXHAUSTIVE Sidon): sets=    60 | 1-anchor CUBE=     0 | 1-anchor LemmaOB=     0 | min_e_a=5
 *      n= 7 M=  63 (EXHAUSTIVE Sidon): sets=204960 | 1-anchor CUBE=163800 | 1-anchor LemmaOB=204960 | min_e_a=5
 *      n= 8 M= 127 (SAMPLED 2000 Sidon): 1-anchor CUBE=2000 | 1-anchor LemmaOB=2000 | min_e_a=12
 *      n= 9 M= 255 (SAMPLED 1500 Sidon): 1-anchor CUBE=1500 | 1-anchor LemmaOB=1500 | min_e_a=35
 *      n=10 M= 511 (SAMPLED  800 Sidon): 1-anchor CUBE= 800 | 1-anchor LemmaOB= 800 | min_e_a=85
 *      n=11 M=1023 (SAMPLED  300 Sidon): 1-anchor CUBE= 300 | 1-anchor LemmaOB= 300 | min_e_a=218
 *      n=13 M=4095 (SAMPLED    9 Greedy-B3, no |N|=3): 1-anchor CUBE=   9 | 1-anchor LemmaOB=   9 | min_e_a=1036
 */

#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>

static int n, M, h, C[16], inC[16384];
static int head[16384], nxt[1<<14];
static int md(long x){ x%=M; return x<0?(int)(x+M):(int)x; }
static unsigned long long rng_s = 0x517CC1B727220A95ULL;
static unsigned long long rng_next(void){ rng_s^=rng_s<<13; rng_s^=rng_s>>7; rng_s^=rng_s<<17; return rng_s; }

/* ==================== PART 1: CASE (c) ==================== */
static int check_ap_quad(int k, int *qa, int *qd, int *qx, int *qy){
  for(int i=0;i<k;i++) for(int j=i+1;j<k;j++){
    int y = inC[md((long)(C[i]+C[j])*h)];
    if(y>=0 && y<k && y!=i && y!=j) return -1;
  }
  int nq = 0;
  for(int a=0;a<k;a++) for(int d=a+1;d<k;d++){
    int s = md(C[a]+C[d]);
    for(int x=a+1;x<k;x++) if(x!=d){
      int yv = md(s - C[x]);
      int y = inC[yv];
      if(y > x && y < k && y != a && y != d){
        nq++;
        if(nq > 1) return -1;
        if(qa){ *qa=a; *qd=d; *qx=x; *qy=y; }
      }
    }
  }
  return nq;
}

static int quad_cube_kills(unsigned qmask1, unsigned qmask2){
  int m = n - 1;
  for(int a=0;a<n;a++){
    int idx[16], q=0;
    for(int i=0;i<n;i++) if(i!=a) idx[q++]=i;
    for(int r=0;r<M;r++) head[r]=-1;
    for(unsigned U=0;U<(1u<<m);U++){
      long s=0;
      for(int j=0;j<m;j++) if(U>>j&1) s+=C[idx[j]]-C[a];
      int val=md(s);
      for(int P=head[val]; P>=0; P=nxt[P]){
        unsigned S=P&~U, T=U&~P;
        int ss=__builtin_popcount(S), tt=__builtin_popcount(T);
        if(ss<tt){unsigned x=S;S=T;T=x;int y=ss;ss=tt;tt=y;}
        unsigned NS=0, NT=0;
        for(int j=0;j<m;j++){ if(S>>j&1) NS|=1u<<idx[j]; if(T>>j&1) NT|=1u<<idx[j]; }
        unsigned POS1 = NT | (ss>tt ? (1u<<a) : 0);
        int self1 = (ss==2 && (ss-tt<=1) && ((NS==qmask1 && POS1==qmask2) || (NS==qmask2 && POS1==qmask1)));
        if(!self1 && (!(NS&qmask1) || !(NS&qmask2))) return 1;
        if(ss-tt<=1){
          unsigned NN=NT|(ss-tt==1?(1u<<a):0);
          int self2 = (__builtin_popcount(NN)==2 && ss==2 && ((NN==qmask1 && NS==qmask2) || (NN==qmask2 && NS==qmask1)));
          if(!self2 && (!(NN&qmask1) || !(NN&qmask2))) return 1;
        }
      }
      nxt[U]=head[val]; head[val]=U;
    }
  }
  return 0;
}

static int check_p6(int ia, int id, int ix, int iy){
  int P[2][2] = {{C[ia], C[id]}, {C[ix], C[iy]}};
  for(int side=0; side<2; side++)
    for(int sw1=0; sw1<2; sw1++){
      int a = P[side][sw1], d = P[side][1-sw1];
      for(int sw2=0; sw2<2; sw2++){
        int x = P[1-side][sw2], y = P[1-side][1-sw2];
        int b = md(3L*a - d - x), t = md(4L*a - 3L*d);
        if(inC[b]>=0 && inC[t]>=0 && b!=t &&
           b!=a && b!=d && b!=x && b!=y &&
           t!=a && t!=d && t!=x && t!=y) return 1;
      }
    }
  return 0;
}

static int subset_anchored_inj(unsigned mask){
  int D[16], kd=0;
  for(int i=0;i<n;i++) if(mask>>i&1) D[kd++]=C[i];
  int m=kd-1;
  static int st_arr[16384], st_id=0;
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

static long long oneq_tot, qcube_kill, no_qcube, p6_fires, open_c, both_D_inj;

static void handle_c_leaf(int qa, int qd, int qx, int qy){
  oneq_tot++;
  unsigned m1 = (1u<<qa)|(1u<<qd), m2 = (1u<<qx)|(1u<<qy);
  unsigned full = (1u<<n) - 1;
  if(subset_anchored_inj(full ^ m1) && subset_anchored_inj(full ^ m2)) both_D_inj++;
  if(quad_cube_kills(m1, m2)) qcube_kill++;
  else {
    no_qcube++;
    if(check_p6(qa, qd, qx, qy)) p6_fires++;
    else open_c++;
  }
}

static void rec_c(int k, int last){
  int qa,qd,qx,qy;
  int nq = check_ap_quad(k, &qa,&qd,&qx,&qy);
  if(nq < 0) return;
  if(k == n){ if(nq == 1) handle_c_leaf(qa,qd,qx,qy); return; }
  for(int x=last+1;x<M;x++){
    if(inC[x]>=0) continue;
    C[k]=x; inC[x]=k; rec_c(k+1, x); inC[x]=-1;
  }
}

static void run_case_c_exhaustive(int nn){
  n = nn; M = (1<<(n-1)) - 1; h = (M + 1) / 2;
  oneq_tot = qcube_kill = no_qcube = p6_fires = open_c = both_D_inj = 0;
  for(int i=0;i<M;i++) inC[i] = -1;
  if(n <= 7){
    C[0]=0; inC[0]=0; rec_c(1, 0);
  } else {
    C[0]=0; inC[0]=0; C[1]=1; inC[1]=1;
    for(int y=2; y<M-1; y++){
      int d = y + 1;
      C[2]=y; inC[y]=2; C[3]=d; inC[d]=3;
      if(check_ap_quad(4, NULL,NULL,NULL,NULL) == 1) rec_c(4, 1);
      inC[y]=-1; inC[d]=-1;
    }
  }
  printf("n=%d M=%3d (EXHAUSTIVE): exact-1-QUAD=%lld | QUADxCUBE_kills=%lld | no_QUAD_wit=%lld | P6=%lld | OPEN_CASE_C=%lld | both_D_inj=%lld\n",
         n, M, oneq_tot, qcube_kill, no_qcube, p6_fires, open_c, both_D_inj);
  fflush(stdout);
}

static void run_case_c_sample(int nn, int trials){
  n = nn; M = (1<<(n-1)) - 1; h = (M + 1) / 2;
  long long found=0, qk=0, p6k=0, openc=0;
  for(int i=0;i<M;i++) inC[i] = -1;
  for(int t=0;t<trials;t++){
    // Half random 1-QUAD, half P6-seeded {0, d, 1, d-1, -d-1, -3d}
    int k = 0;
    if(t % 2 == 0){
      int d = 3 + rng_next()%(M-4);
      C[0]=0; C[1]=d; C[2]=1; C[3]=md(d-1);
      if(C[1]==C[2]||C[1]==C[3]||C[2]==C[3]||C[3]==0) continue;
      k = 4;
    } else {
      int d = 3 + rng_next()%(M-4);
      C[0]=0; C[1]=d; C[2]=1; C[3]=md(d-1);
      C[4]=md(-d-1); C[5]=md(-3L*d);
      int ok=1;
      for(int i=0;i<6;i++) for(int j=i+1;j<6;j++) if(C[i]==C[j]) ok=0;
      if(!ok) continue;
      k = 6;
    }
    for(int i=0;i<k;i++) inC[C[i]]=i;
    int qa,qd,qx,qy;
    if(check_ap_quad(k, &qa,&qd,&qx,&qy) != 1){
      for(int i=0;i<k;i++) inC[C[i]]=-1;
      continue;
    }
    int tries=0;
    while(k < n && tries < 4000){
      tries++;
      int x = 1 + rng_next()%(M-1);
      if(inC[x]>=0) continue;
      C[k]=x; inC[x]=k;
      if(check_ap_quad(k+1, &qa,&qd,&qx,&qy) == 1) k++;
      else inC[x]=-1;
    }
    if(k == n){
      found++;
      check_ap_quad(n, &qa,&qd,&qx,&qy);
      unsigned m1=(1u<<qa)|(1u<<qd), m2=(1u<<qx)|(1u<<qy);
      if(quad_cube_kills(m1, m2)) qk++;
      else if(check_p6(qa,qd,qx,qy)) p6k++;
      else openc++;
    }
    for(int i=0;i<k;i++) inC[C[i]]=-1;
  }
  printf("n=%d M=%3d (SAMPLED %lld valid 1-QUAD, 50%% P6-seeded): QUADxCUBE_kills=%lld | P6=%lld | OPEN_CASE_C=%lld\n",
         n, M, found, qk, p6k, openc);
}

/* ==================== PART 2: PARSEVAL IDENTITY ==================== */
static void verify_parseval_identity(void){
  printf("=== [Part 2] Group-Ring / Parseval Cosine-Product Excess Identity Check ===\n");
  // Test on binary set, hard 1-AP set, and Case (d) set at n=6 (M=31) and n=7 (M=63)
  int sets6[3][6] = {
    {0, 1, 2, 4, 8, 16},     // binary (e_0 = 1, others higher? wait: Rule-1-free everywhere!)
    {0, 1, 3, 8, 12, 18},    // Case (d) AP-free QUAD-free mod 31 (no triple fibres!)
    {0, 1, 16, 3, 26, 27}    // S*-hard 1-AP set mod 31
  };
  const char *names[3] = {"Binary {0,1,2,4,8,16}", "Case(d) {0,1,3,8,12,18}", "1-AP Hard {0,1,16,3,26,27}"};
  M = 31; n = 6; int m = 5;
  double pi2 = 2.0 * acos(-1.0);
  for(int s=0;s<3;s++){
    double max_err = 0.0;
    int min_ea = 999, max_f = 0;
    for(int a=0;a<n;a++){
      int cnt[31]={0};
      for(unsigned U=0;U<(1u<<m);U++){
        int sum=0, q=0;
        for(int i=0;i<n;i++) if(i!=a){ if(U>>q&1) sum = md(sum + sets6[s][i] - sets6[s][a]); q++; }
        cnt[sum]++;
      }
      int dist=0;
      for(int r=0;r<M;r++){ if(cnt[r]) dist++; if(cnt[r]>max_f) max_f=cnt[r]; }
      int ea = (1<<m) - dist;
      if(ea < min_ea) min_ea = ea;
      double lhs = 0.0;
      for(int r=1;r<M;r++){
        double prod = 1.0;
        for(int i=0;i<n;i++) if(i!=a){
          double ang = pi2 * r * (sets6[s][i] - sets6[s][a]) / M;
          double re = 1.0 + cos(ang), im = sin(ang);
          prod *= (re*re + im*im);
        }
        lhs += prod;
      }
      double rhs = 2.0 * M * ea - (M + 1);
      double err = fabs(lhs - rhs);
      if(err > max_err) max_err = err;
    }
    printf("  n=6 M=31 %-26s: max_fibre=%d, min_e_a=%d, max|Parseval_LHS - (2Me_a - M - 1)| = %.2e\n",
           names[s], max_f, min_ea, max_err);
  }
}

/* ==================== PART 3: CASE (d) & LEMMA OB ==================== */
typedef struct { unsigned S, T; int k; } crel_t;

static int analyze_sidon_ob(int *min_e){
  int m = n - 1, res = 0;
  *min_e = 999999;
  static crel_t A[16][1024];
  int na[16]={0};
  for(int a=0;a<n;a++){
    int idx[16], q=0;
    for(int i=0;i<n;i++) if(i!=a) idx[q++]=i;
    for(int r=0;r<M;r++) head[r]=-1;
    int dist=0; na[a]=0;
    for(unsigned U=0;U<(1u<<m);U++){
      long s=0;
      for(int j=0;j<m;j++) if(U>>j&1) s+=C[idx[j]]-C[a];
      int val=md(s);
      if(head[val]<0) dist++;
      for(int P=head[val]; P>=0; P=nxt[P]){
        unsigned S=P&~U, T=U&~P;
        int ss=__builtin_popcount(S), tt=__builtin_popcount(T);
        if(ss<tt){unsigned x=S;S=T;T=x;int y=ss;ss=tt;tt=y;}
        unsigned NS=0, NT=0;
        for(int j=0;j<m;j++){ if(S>>j&1) NS|=1u<<idx[j]; if(T>>j&1) NT|=1u<<idx[j]; }
        int dup=0;
        for(int z=0;z<na[a];z++) if(A[a][z].S==NS && A[a][z].T==NT){ dup=1; break; }
        if(!dup && na[a]<1024) A[a][na[a]++] = (crel_t){NS, NT, ss-tt};
      }
      nxt[U]=head[val]; head[val]=U;
    }
    int ea = (1<<m) - dist;
    if(ea < *min_e) *min_e = ea;
    for(int i=0;i<na[a];i++) for(int j=0;j<na[a];j++) if(i!=j){
      if(!(A[a][i].S & A[a][j].S)) res |= 1;
      if(A[a][i].k == 0 && !(A[a][i].T & A[a][j].S) && !(A[a][i].S==A[a][j].T && A[a][i].T==A[a][j].S)) res |= 1;
      if(A[a][i].k >= A[a][j].k && !(A[a][i].S & A[a][j].T)) res |= 2;
    }
  }
  return res;
}

static long long d_tot, d_1cube, d_1ob, d_minea;
static void rec_d(int k, int last){
  if(k == n){
    for(int i=0;i<n;i++) inC[C[i]]=i;
    int bad=0;
    for(int i=0;i<n&&!bad;i++) for(int j=i+1;j<n;j++) if(inC[md((long)(C[i]+C[j])*h)]>=0){ bad=1; break; }
    for(int a=0;a<n&&!bad;a++) for(int b=a+1;b<n&&!bad;b++)
      for(int c=a+1;c<n&&!bad;c++) if(c!=b)
        for(int d=c+1;d<n;d++) if(d!=b && (C[a]+C[b]-C[c]-C[d])%M==0){ bad=1; break; }
    if(!bad){
      d_tot++;
      int me; int r = analyze_sidon_ob(&me);
      if(me < d_minea) d_minea = me;
      if(r & 1) d_1cube++;
      if(r & 2) d_1ob++;
    }
    for(int i=0;i<n;i++) inC[C[i]]=-1;
    return;
  }
  for(int x=last+1;x<M;x++){ C[k]=x; rec_d(k+1, x); }
}

static int is_sidon_prefix(int k){
  int x = C[k-1];
  for(int a=0;a<k;a++) for(int b=a;b<k;b++){
    for(int c=0;c<k-1;c++) if(md(C[a]+C[b]) == md(C[c]+x) && !(a==c && b==k-1)) return 0;
    if(md(C[a]+C[b]) == md(2L*x) && !(a==k-1 && b==k-1)) return 0;
  }
  return 1;
}

static int is_b3_prefix(int k){
  if(!is_sidon_prefix(k)) return 0;
  // Check all 3-multisets sums distinct mod M
  static int st_b3[16384], sid=0;
  sid++;
  for(int a=0;a<k;a++) for(int b=a;b<k;b++) for(int c=b;c<k;c++){
    int s = md((long)C[a]+C[b]+C[c]);
    if(st_b3[s]==sid) return 0;
    st_b3[s]=sid;
  }
  return 1;
}

static void run_case_d_tests(void){
  printf("=== [Part 3] Case (d) Sidon & Greedy-B3 Single-Anchor Lemma OB Verification ===\n");
  for(int nn=6; nn<=7; nn++){
    n = nn; M = (1<<(n-1)) - 1; h = (M + 1) / 2;
    for(int i=0;i<M;i++) inC[i] = -1;
    d_tot = d_1cube = d_1ob = 0; d_minea = 999999;
    C[0]=0; rec_d(1, 0);
    printf("  n=%2d M=%4d (EXHAUSTIVE Sidon): sets=%6lld | 1-anchor CUBE=%6lld | 1-anchor LemmaOB=%6lld | min_e_a=%lld\n",
           n, M, d_tot, d_1cube, d_1ob, d_minea);
  }
  int samp_cnt[4] = {2000, 1500, 800, 300};
  for(int nn=8; nn<=11; nn++){
    n = nn; M = (1<<(n-1)) - 1; h = (M + 1) / 2;
    int SAMP = samp_cnt[nn-8];
    d_tot = d_1cube = d_1ob = 0; d_minea = 999999;
    for(int s=0;s<SAMP;s++){
      C[0]=0; int k=1, tries=0;
      while(k < n){
        if(++tries > 30000){ k=1; tries=0; }
        int x = 1 + rng_next()%(M-1);
        int dup=0; for(int i=0;i<k;i++) if(C[i]==x) dup=1;
        if(dup) continue;
        C[k]=x;
        if(is_sidon_prefix(k+1)) k++;
      }
      d_tot++;
      int me; int r = analyze_sidon_ob(&me);
      if(me < d_minea) d_minea = me;
      if(r & 1) d_1cube++;
      if(r & 2) d_1ob++;
    }
    printf("  n=%2d M=%4d (SAMPLED %4lld Sidon): 1-anchor CUBE=%4lld | 1-anchor LemmaOB=%4lld | min_e_a=%lld\n",
           n, M, d_tot, d_1cube, d_1ob, d_minea);
  }
  // Also test greedy B_3 sets at n = 13 (M = 4095, avoiding all |N|=3 coincidences!)
  {
    n = 13; M = 4095; h = 2048;
    d_tot = d_1cube = d_1ob = 0; d_minea = 999999;
    for(int s=0;s<50;s++){
      C[0]=0; int k=1, tries=0;
      while(k < n && tries < 60000){
        tries++;
        int x = 1 + rng_next()%(M-1);
        int dup=0; for(int i=0;i<k;i++) if(C[i]==x) dup=1;
        if(dup) continue;
        C[k]=x;
        if(is_b3_prefix(k+1)) k++;
      }
      if(k == n){
        d_tot++;
        int me; int r = analyze_sidon_ob(&me);
        if(me < d_minea) d_minea = me;
        if(r & 1) d_1cube++;
        if(r & 2) d_1ob++;
      }
    }
    printf("  n=13 M=4095 (SAMPLED %4lld Greedy-B3, no |N|=3): 1-anchor CUBE=%4lld | 1-anchor LemmaOB=%4lld | min_e_a=%lld\n",
           d_tot, d_1cube, d_1ob, d_minea);
  }
}

int main(int argc, char **argv){
  int full = (argc > 1 && strcmp(argv[1], "full") == 0);
  printf("=== [Part 1] Case (c) Single-QUAD Verification ===\n");
  run_case_c_exhaustive(6);
  run_case_c_exhaustive(7);
  if(full) run_case_c_exhaustive(8);
  run_case_c_sample(9, 2000);
  run_case_c_sample(10, 1000);
  verify_parseval_identity();
  run_case_d_tests();
  return 0;
}
