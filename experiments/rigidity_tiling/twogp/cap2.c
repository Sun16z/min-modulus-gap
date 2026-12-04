/* Round-8 measurements.  For every anchor a: gamma^(a)_{b,c} = C_{b-a,c-a}/(N/4) and f^(a)_b = F_{b-a}/(N/2).
   Reports min_a (r_a+f_a), avg_a (r_a+f_a), and the anchor-free triple weight
     W(a,b,c) = 4(g^(a)_bc + g^(b)_ac + g^(c)_ab) + 2(f^(a)_b + f^(a)_c + f^(b)_a + f^(b)_c + f^(c)_a + f^(c)_b),
   with avg W = 12 * avg_a (r_a + f_a) exactly (checked).  Also max single f_x.
   Usage: cap2 set s M a_1..a_s [sym]   (sym: set invariant under i -> i+1 index rotation, e.g. binary; uses anchor 0 only)
          cap2 all s lo hi */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static int s, m; static long M;
static long *sum; static unsigned char *inB, *inS; static long *Bl;
static double G[32][32][32], Fx[32][32];   /* G[a][b][c], Fx[a][b] with original indices */
static void anchor(long *A, int a) {
  long D[32]; int id[32], k = 0; long N = 1L << m, Q = N / 4;
  for (int i = 0; i < s; i++) if (i != a) { id[k] = i; D[k++] = ((A[i] - A[a]) % M + M) % M; }
  sum[0] = 0;
  for (long x = 1; x < N; x++) { long low = x & -x; sum[x] = (sum[x ^ low] + D[__builtin_ctzl(low)]) % M; }
  for (long x = 0; x < N; x++) inS[sum[x]] = 1;
  for (int i = 0; i < m; i++) { long F = 0; for (long x = 0; x < N; x++) if (!(x >> i & 1)) F += inS[(sum[x] - D[i] + M) % M]; Fx[a][id[i]] = (double)F / (N / 2); }
  for (long x = 0; x < N; x++) inS[sum[x]] = 0;
  for (int x = 0; x < m; x++) for (int y = x + 1; y < m; y++) {
    long cnt = 0;
    for (long mask = 0; mask < N; mask++) if (!(mask >> x & 1) && !(mask >> y & 1)) { Bl[cnt++] = sum[mask]; inB[sum[mask]] = 1; }
    long t[3] = { ((2*D[x]-D[y]) % M + M) % M, ((D[x]-2*D[y]) % M + 2*M) % M, ((2*D[x]-2*D[y]) % M + 2*M) % M };
    long r = 0;
    for (long i = 0; i < cnt; i++) for (int j = 0; j < 3; j++) r += inB[(Bl[i] - t[j] + M) % M];
    for (long i = 0; i < cnt; i++) inB[Bl[i]] = 0;
    G[a][id[x]][id[y]] = G[a][id[y]][id[x]] = (double)r / Q;
  }
}
typedef struct { double minRF, avgRF, maxW, avgW, maxf, maxWa; int tW[3], tWa[3]; } R;
static double Wpart(int a, int b, int c) { return 4 * G[a][b][c] + 2 * (Fx[a][b] + Fx[a][c]); }
static R summarize(void) {
  R o = {9, 0, 0, 0, 0, 0, {0,0,0}, {0,0,0}}; double P = m * (m - 1) / 2.0;
  for (int a = 0; a < s; a++) { double g = 0, f = 0;
    for (int b = 0; b < s; b++) if (b != a) { f += Fx[a][b]; if (Fx[a][b] > o.maxf) o.maxf = Fx[a][b];
      for (int c = b + 1; c < s; c++) if (c != a) g += G[a][b][c]; }
    double rf = g / P + f / m; if (rf < o.minRF) o.minRF = rf; o.avgRF += rf / s; }
  double n = 0;
  for (int a = 0; a < s; a++) for (int b = a + 1; b < s; b++) for (int c = b + 1; c < s; c++) {
    double W = 4 * (G[a][b][c] + G[b][a][c] + G[c][a][b]) + 2 * (Fx[a][b] + Fx[a][c] + Fx[b][a] + Fx[b][c] + Fx[c][a] + Fx[c][b]);
    if (W > o.maxW) { o.maxW = W; o.tW[0] = a; o.tW[1] = b; o.tW[2] = c; } o.avgW += W; n++;
    int tr[3][3] = {{a,b,c},{b,a,c},{c,a,b}};
    for (int j = 0; j < 3; j++) { double w = Wpart(tr[j][0], tr[j][1], tr[j][2]);
      if (w > o.maxWa) { o.maxWa = w; o.tWa[0] = tr[j][0]; o.tWa[1] = tr[j][1]; o.tWa[2] = tr[j][2]; } } }
  o.avgW /= n; return o;
}
static void detail(const char *tag, int a, int b, int c) {
  int tr[3][3] = {{a,b,c},{b,a,c},{c,a,b}};
  printf("  %s triple (%d,%d,%d):", tag, a, b, c);
  for (int j = 0; j < 3; j++) { int p = tr[j][0], q = tr[j][1], r = tr[j][2];
    printf(" [anchor %d: gamma=%.4f f_%d=%.4f f_%d=%.4f W_a=%.4f]", p, G[p][q][r], q, Fx[p][q], r, Fx[p][r], Wpart(p, q, r)); }
  printf("\n");
}
static int valid(long *A) {
  long tot = 0; for (int i = 0; i < s; i++) tot += A[i]; tot %= M;
  int c[32] = {0}; c[0] = s;
  for (;;) {
    long t = 0; int all1 = 1; for (int i = 0; i < s; i++) { t += c[i] * A[i]; if (c[i] != 1) all1 = 0; }
    if (!all1 && t % M == tot) return 0;
    int i = s - 2; while (i >= 0 && c[i] == 0) i--; if (i < 0) break;
    c[i]--; int rest = c[s - 1]; c[s - 1] = 0; c[i + 1] = rest + 1;
  }
  return 1;
}
static void alloc(void) { long N = 1L << m; sum = malloc(N * sizeof(long)); Bl = malloc(N * sizeof(long)); inB = calloc(M + 1, 1); inS = calloc(M + 1, 1); }
int main(int argc, char **argv) {
  if (!strcmp(argv[1], "set")) {
    s = atoi(argv[2]); m = s - 1; M = atol(argv[3]); long A[32]; for (int i = 0; i < s; i++) A[i] = atol(argv[4 + i]);
    int sym = argc > 4 + s && !strcmp(argv[4 + s], "sym"); alloc();
    if (sym) { anchor(A, 0);
      for (int a = 1; a < s; a++) for (int b = 0; b < s; b++) { Fx[a][b] = Fx[0][(b - a + s) % s];
        for (int c = 0; c < s; c++) G[a][b][c] = G[0][(b - a + s) % s][(c - a + s) % s]; } }
    else for (int a = 0; a < s; a++) anchor(A, a);
    R o = summarize();
    printf("s=%d M=%ld: min_a(r+f)=%.4f avg_a(r+f)=%.4f | W: avg %.4f (=12*avg %.4f) max %.4f | max f_x %.4f | max W_a %.4f\n", s, M, o.minRF, o.avgRF, o.avgW, 12 * o.avgRF, o.maxW, o.maxf, o.maxWa);
    detail("max W", o.tW[0], o.tW[1], o.tW[2]); detail("max W_a", o.tWa[0], o.tWa[1], o.tWa[2]);
    return 0;
  }
  s = atoi(argv[2]); m = s - 1; long lo = atol(argv[3]), hi = atol(argv[4]);
  for (M = lo | 1; M <= hi; M += 2) {
    alloc(); long A[32]; A[0] = 0; int idx[32]; long nv = 0; double wMin = 0, wAvg = 0, wMaxW = 0, wAvgW = 0, wf = 0, wWa = 0; long wA[32] = {0}, wAW[32] = {0}, wAWa[32] = {0};
    for (int i = 1; i < s; i++) idx[i] = i;
    for (;;) {
      for (int i = 1; i < s; i++) A[i] = idx[i];
      if (valid(A)) { nv++; for (int a = 0; a < s; a++) anchor(A, a); R o = summarize();
        if (o.minRF > wMin) wMin = o.minRF; if (o.avgRF > wAvg) { wAvg = o.avgRF; memcpy(wA, A, sizeof A); }
        if (o.maxW > wMaxW) { wMaxW = o.maxW; memcpy(wAW, A, sizeof A); } if (o.maxWa > wWa) { wWa = o.maxWa; memcpy(wAWa, A, sizeof A); } if (o.avgW > wAvgW) wAvgW = o.avgW; if (o.maxf > wf) wf = o.maxf; }
      int i = s - 1; while (i >= 1 && idx[i] == M - s + i) i--; if (i < 1) break;
      idx[i]++; for (int j = i + 1; j < s; j++) idx[j] = idx[j - 1] + 1;
    }
    if (nv) { printf("s=%d M=%ld valid=%ld | max over sets: min_a(r+f) %.4f, avg_a(r+f) %.4f, avg W %.4f, max W %.4f, max f_x %.4f | worst avg set:",
                     s, M, nv, wMin, wAvg, wAvgW, wMaxW, wf); for (int i = 0; i < s; i++) printf(" %ld", wA[i]);
      printf(" | max W_a %.4f | max-W set:", wWa); for (int i = 0; i < s; i++) printf(" %ld", wAW[i]);
      printf(" | max-W_a set:"); for (int i = 0; i < s; i++) printf(" %ld", wAWa[i]); printf("\n"); }
    fflush(stdout); free(sum); free(Bl); free(inB); free(inS);
  }
}
