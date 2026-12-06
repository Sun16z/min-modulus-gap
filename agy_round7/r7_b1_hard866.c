/*
 * 第七輪 B1 攻堅驗證程式（一）：r7_b1_hard866.c
 * 檢驗兩組 n = 8 基準反例、統計 n = 6, 7, 8 全部困難集合（180 / 4,896 / 866 組），
 * 並驗證定理 B1-Validity（D = C \ {0, 2y} 必為 IsValidMod）與修正版猜想 AP-Q1*。
 *
 * 1. 編譯指令：
 *    cc -O3 agy_round7/r7_b1_hard866.c -o /tmp/r7_b1_hard866
 *
 * 2. 執行指令：
 *    /tmp/r7_b1_hard866
 *
 * 3. 預期輸出：
 *    === [Benchmark 1] {0, 1, 7, 61, 64, 69, 93, 111} mod 127 ===
 *      AP: 0 + 1 = 2*64 | parallel pairs = 0 | equal-size exchanges = 1
 *      Internal D = C1 \ {0,1} anchor-111 CUBE collision: 2*111 + 69 == 7 + 64 + 93 (mod 127) [J=empty, kills C1!]
 *      Killing W-anchors count = 5 / 5 (anchors: 7, 61, 69, 93, 111)
 *    === [Benchmark 2] {0, 1, 8, 60, 64, 66, 80, 95} mod 127 ===
 *      AP: 0 + 1 = 2*64 | parallel pairs = 0 | equal-size exchanges = 0
 *      Internal D = C2 \ {0,1} anchor-95 CUBE collision: 3*95 + 60 == 8 + 64 + 66 + 80 (mod 127) [J=empty, kills C2!]
 *      Killing W-anchors count = 3 / 5 (anchors: 66, 80, 95; surviving W-anchors: 8, 60)
 *    === [Exhaustive Hard-Set & Theorem B1-Validity Statistics: n = 6, 7, 8] ===
 *    n=6 M= 31: hard= 180 | W-killers hist [1:120 2:60] | D_inj=  60 D_valid=  60 | no_par(all)=0 no_par(D_inj)=0
 *    n=7 M= 63: hard=4896 | W-killers hist [1:288 2:2880 3:1368 4:360] | D_inj=2376 D_valid=2376 | no_par(all)=0 no_par(D_inj)=0
 *    n=8 M=127: hard= 866 | W-killers hist [2:36 3:200 4:408 5:222] | D_inj=  48 D_valid=  44 | no_par(all)=6 no_par(D_inj)=0
 *      (Note at n=8: 4 sets have D anchored-injective yet NOT IsValidMod, e.g. D={64,8,50,51,110,112} mod 127)
 */

#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static int n, M, h, C[12], inC[256];
static int head[256], nxt[1<<11];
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

static int cubekill_anchor(unsigned edge, int a){
  int m = n - 1, idx[12], k = 0;
  for(int i=0;i<n;i++) if(i!=a) idx[k++] = i;
  for(int r=0;r<M;r++) head[r] = -1;
  for(unsigned U=0;U<(1u<<m);U++){
    long s = 0;
    for(int j=0;j<m;j++) if(U>>j&1) s += C[idx[j]] - C[a];
    int val = md(s);
    for(int P=head[val]; P>=0; P=nxt[P]){
      unsigned S = P & ~U, T = U & ~P;
      int ss=__builtin_popcount(S), tt=__builtin_popcount(T);
      if(ss<tt){ unsigned x=S; S=T; T=x; int y=ss; ss=tt; tt=y; }
      unsigned NS=0, NT=0;
      for(int j=0;j<m;j++){ if(S>>j&1) NS |= 1u<<idx[j]; if(T>>j&1) NT |= 1u<<idx[j]; }
      if(!(NS & edge)) return 1;
      if(ss - tt <= 1){
        unsigned NN = NT | (ss-tt==1 ? (1u<<a) : 0);
        if(!(NN & edge)) return 1;
      }
    }
    nxt[U] = head[val]; head[val] = U;
  }
  return 0;
}

static int D_anchored_inj(const int *D, int kd){
  int m = kd - 1;
  for(int a=0;a<kd;a++){
    int seen[256] = {0};
    for(unsigned U=0;U<(1u<<m);U++){
      long s=0; int q=0;
      for(int i=0;i<kd;i++) if(i!=a){ if(U>>q&1) s += D[i] - D[a]; q++; }
      int v = md(s);
      if(seen[v]) return 0;
      seen[v] = 1;
    }
  }
  return 1;
}

static int D_valid_rec(const int *D, int kd, int idx, int left, long sum, int all1){
  if(idx == kd - 1){
    int c = left;
    if(all1 && c == 1) return 1;
    if(md(sum + (long)c * D[idx]) == 0) return 0;
    return 1;
  }
  for(int c=0;c<=left;c++)
    if(!D_valid_rec(D, kd, idx+1, left-c, sum+(long)c*D[idx], all1 && (c==1))) return 0;
  return 1;
}

static int D_is_valid(const int *D, int kd){
  long Q = 0; for(int i=0;i<kd;i++) Q += D[i];
  return D_valid_rec(D, kd, 0, kd, -Q, 1);
}

static int count_eq_exch(int vi, int yi){
  int W[12], nw=0;
  for(int i=1;i<n;i++) if(i!=vi && i!=yi) W[nw++]=C[i];
  int cnt=0;
  for(unsigned U=0;U<(1u<<nw);U++){
    int su=__builtin_popcount(U);
    long s1=0; for(int j=0;j<nw;j++) if(U>>j&1) s1+=W[j];
    for(unsigned V=0;V<(1u<<nw);V++) if(!(U&V) && __builtin_popcount(V)==su){
      long s2=0; for(int j=0;j<nw;j++) if(V>>j&1) s2+=W[j];
      if(md(s1-s2)==C[vi]) cnt++;
    }
  }
  return cnt;
}

static void inspect_benchmark(const char *label, const int *vals){
  n = 8; M = 127; h = 64;
  for(int i=0;i<M;i++) inC[i] = -1;
  for(int i=0;i<n;i++){ C[i] = vals[i]; inC[C[i]] = i; }
  int vi = inC[1], yi = inC[64];
  unsigned edge = (1u<<0)|(1u<<vi);
  int np = 0;
  for(int i=1;i<n;i++) if(i!=vi && i!=yi){
    int j = inC[md(C[i]+1)];
    if(j>0 && j!=vi && j!=yi) np++;
  }
  int eqx = count_eq_exch(vi, yi);
  printf("=== [%s] {0, 1, %d, %d, 64, %d, %d, %d} mod 127 ===\n",
         label, vals[2], vals[3], vals[5], vals[6], vals[7]);
  printf("  AP: 0 + 1 = 2*64 | parallel pairs = %d | equal-size exchanges = %d\n", np, eqx);

  // Find internal D = C \ {0, 1} collision
  int D[6], kd=0;
  for(int i=1;i<n;i++) if(i!=vi) D[kd++]=C[i];
  int found_int = 0;
  for(int a=0;a<kd && !found_int;a++){
    int idx[6], q=0;
    for(int i=0;i<kd;i++) if(i!=a) idx[q++]=D[i];
    int prev[128]; for(int r=0;r<M;r++) prev[r]=-1;
    for(unsigned U=0;U<32;U++){
      long s=0; for(int j=0;j<5;j++) if(U>>j&1) s += idx[j] - D[a];
      int v = md(s);
      if(prev[v] >= 0){
        unsigned P = prev[v];
        unsigned S = P & ~U, T = U & ~P;
        if(__builtin_popcount(S) < __builtin_popcount(T)){ unsigned tmp=S; S=T; T=tmp; }
        int k = __builtin_popcount(S) - __builtin_popcount(T);
        printf("  Internal D = %s \\ {0,1} anchor-%d CUBE collision: %d*%d",
               label[10]=='1'?"C1":"C2", D[a], k, D[a]);
        for(int j=0;j<5;j++) if(T>>j&1) printf(" + %d", idx[j]);
        printf(" == ");
        int first=1;
        for(int j=0;j<5;j++) if(S>>j&1){ if(!first) printf(" + "); printf("%d", idx[j]); first=0; }
        printf(" (mod 127) [J=empty, kills %s!]\n", label[10]=='1'?"C1":"C2");
        found_int = 1; break;
      }
      prev[v] = U;
    }
  }

  int wk=0, klist[8], slist[8], ns=0;
  for(int i=1;i<n;i++) if(i!=vi && i!=yi){
    if(cubekill_anchor(edge, i)) klist[wk++] = C[i];
    else slist[ns++] = C[i];
  }
  printf("  Killing W-anchors count = %d / 5 (anchors:", wk);
  for(int i=0;i<wk;i++) printf("%s %d", i?",":"", klist[i]);
  if(ns){
    printf("; surviving W-anchors:");
    for(int i=0;i<ns;i++) printf("%s %d", i?",":"", slist[i]);
  }
  printf(")\n");
}

static long hard_tot, D_inj_cnt, D_val_cnt, no_par_all, no_par_Dinj;
static long wk_hist[12];
static int ex_nonval[6], has_ex;

static void rec(int k, int last){
  unsigned E[64]; int ne;
  if(edges(k,E,&ne)) return;
  if(k == n){
    if(ne != 1) return;
    int vi=-1; for(int i=1;i<n;i++) if(E[0]>>i&1) vi=i;
    int yi = inC[md((long)C[vi]*h)];
    if(cubekill_anchor(E[0], 0)) return;
    if(cubekill_anchor(E[0], vi)) return;
    if(cubekill_anchor(E[0], yi)) return;
    hard_tot++;
    int wk=0;
    for(int i=1;i<n;i++) if(i!=vi && i!=yi) if(cubekill_anchor(E[0], i)) wk++;
    wk_hist[wk]++;

    int D[12], kd=0;
    for(int i=1;i<n;i++) if(i!=vi) D[kd++]=C[i];
    int inj = D_anchored_inj(D, kd);
    int val = inj ? D_is_valid(D, kd) : 0;
    if(inj) D_inj_cnt++;
    if(val) D_val_cnt++;
    if(inj && !val && !has_ex){ has_ex=1; memcpy(ex_nonval, D, sizeof(int)*kd); }

    int np=0;
    for(int i=1;i<n;i++) if(i!=vi && i!=yi){
      int j = inC[md(C[i]+C[vi])];
      if(j>0 && j!=vi && j!=yi) np++;
    }
    if(np == 0){
      no_par_all++;
      if(inj) no_par_Dinj++;
    }
    return;
  }
  for(int x=last+1;x<M;x++){
    if(inC[x]>=0) continue;
    C[k]=x; inC[x]=k; rec(k+1, x); inC[x]=-1;
  }
}

int main(void){
  int b1[8] = {0, 1, 7, 61, 64, 69, 93, 111};
  int b2[8] = {0, 1, 8, 60, 64, 66, 80, 95};
  inspect_benchmark("Benchmark 1", b1);
  inspect_benchmark("Benchmark 2", b2);

  printf("=== [Exhaustive Hard-Set & Theorem B1-Validity Statistics: n = 6, 7, 8] ===\n");
  for(int nn=6; nn<=8; nn++){
    n = nn; M = (1<<(n-1)) - 1; h = (M + 1) / 2;
    hard_tot = D_inj_cnt = D_val_cnt = no_par_all = no_par_Dinj = 0;
    memset(wk_hist, 0, sizeof(wk_hist));
    has_ex = 0;
    for(int i=0;i<M;i++) inC[i] = -1;
    C[0]=0; inC[0]=0;
    if(n >= 8){ C[1]=1; inC[1]=1; C[2]=h; inC[h]=2; rec(3, 1); }
    else rec(1, 0);
    printf("n=%d M=%3d: hard=%4ld | W-killers hist [", n, M, hard_tot);
    int first=1;
    for(int i=0;i<=n;i++) if(wk_hist[i]){ if(!first) printf(" "); printf("%d:%ld", i, wk_hist[i]); first=0; }
    printf("] | D_inj=%4ld D_valid=%4ld | no_par(all)=%ld no_par(D_inj)=%ld\n",
           D_inj_cnt, D_val_cnt, no_par_all, no_par_Dinj);
    if(n == 8 && has_ex){
      printf("  (Note at n=8: %ld sets have D anchored-injective yet NOT IsValidMod, e.g. D={%d,%d,%d,%d,%d,%d} mod 127)\n",
             D_inj_cnt - D_val_cnt, ex_nonval[0], ex_nonval[1], ex_nonval[2], ex_nonval[3], ex_nonval[4], ex_nonval[5]);
    }
  }
  return 0;
}
