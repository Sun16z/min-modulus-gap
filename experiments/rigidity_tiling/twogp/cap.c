/* Round-7 capacity measurements.  Per anchor: pair ratios C_xy/(N/4), two-sided part beta = R(2x-2y)/(N/4),
   triple ratio (C_xy+C_yz+C_zx)/(3N/4), fallback fraction f = F/(mN/2), r = avg pair ratio.
   Usage:  cap set s M a_1..a_s [anchor|-1]      (one set; -1 = all anchors)
           cap all s lo hi                       (every valid s-set containing 0, odd M in [lo,hi]) */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static int s, m; static long M;
static long *sum; static unsigned char *inB, *inS; static long *Bl;
typedef struct { double r, maxpair, maxbeta, f, maxtri; } St;
static St stats(long *A, int b) {
  long D[32]; int k = 0; long N = 1L << m, Q = N / 4; St st = {0, 0, 0, 0, 0};
  for (int i = 0; i < s; i++) if (i != b) D[k++] = ((A[i] - A[b]) % M + M) % M;
  sum[0] = 0;
  for (long x = 1; x < N; x++) { long low = x & -x; sum[x] = (sum[x ^ low] + D[__builtin_ctzl(low)]) % M; }
  for (long x = 0; x < N; x++) inS[sum[x]] = 1;
  double F = 0;
  for (long x = 0; x < N; x++) for (int i = 0; i < m; i++) if (!(x >> i & 1)) F += inS[(sum[x] - D[i] + M) % M];
  for (long x = 0; x < N; x++) inS[sum[x]] = 0;
  st.f = F / (m * (double)N / 2);
  static double C[32][32];
  double sr = 0;
  for (int x = 0; x < m; x++) for (int y = x + 1; y < m; y++) {
    long cnt = 0;
    for (long mask = 0; mask < N; mask++) if (!(mask >> x & 1) && !(mask >> y & 1)) { Bl[cnt++] = sum[mask]; inB[sum[mask]] = 1; }
    long t1 = ((2*D[x]-D[y]) % M + M) % M, t2 = ((D[x]-2*D[y]) % M + 2*M) % M, t3 = ((2*D[x]-2*D[y]) % M + 2*M) % M;
    long r1 = 0, r2 = 0, r3 = 0;
    for (long i = 0; i < cnt; i++) { long v = Bl[i]; r1 += inB[(v - t1 + M) % M]; r2 += inB[(v - t2 + M) % M]; r3 += inB[(v - t3 + M) % M]; }
    for (long i = 0; i < cnt; i++) inB[Bl[i]] = 0;
    double c = (double)(r1 + r2 + r3) / Q; C[x][y] = C[y][x] = c; sr += c;
    if (c > st.maxpair) st.maxpair = c; if ((double)r3 / Q > st.maxbeta) st.maxbeta = (double)r3 / Q;
  }
  st.r = sr / (m * (m - 1) / 2.0);
  for (int x = 0; x < m; x++) for (int y = x + 1; y < m; y++) for (int z = y + 1; z < m; z++) {
    double t = (C[x][y] + C[y][z] + C[x][z]) / 3; if (t > st.maxtri) st.maxtri = t; }
  return st;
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
    int b0 = atoi(argv[4 + s]); alloc();
    for (int b = 0; b < s; b++) { if (b0 >= 0 && b != b0) continue; St t = stats(A, b);
      printf("s=%d M=%ld b=%d: r=%.4f f=%.4f r+f=%.4f maxpair=%.4f maxbeta=%.4f maxtriple=%.4f\n", s, M, b, t.r, t.f, t.r + t.f, t.maxpair, t.maxbeta, t.maxtri); }
    return 0;
  }
  s = atoi(argv[2]); m = s - 1; long lo = atol(argv[3]), hi = atol(argv[4]);
  for (M = lo | 1; M <= hi; M += 2) {
    alloc();
    long A[32]; A[0] = 0; int idx[32]; long nv = 0;
    double wRF = 0, anyTri = 0, bestTri = 0, anyBeta = 0, bestBeta = 0; long wA[32] = {0};
    for (int i = 1; i < s; i++) idx[i] = i;
    for (;;) {
      for (int i = 1; i < s; i++) A[i] = idx[i];
      if (valid(A)) { nv++; double mRF = 9, mTri = 9, mBeta = 9;
        for (int b = 0; b < s; b++) { St t = stats(A, b);
          if (t.r + t.f < mRF) mRF = t.r + t.f; if (t.maxtri < mTri) mTri = t.maxtri; if (t.maxbeta < mBeta) mBeta = t.maxbeta;
          if (t.maxtri > anyTri) anyTri = t.maxtri; if (t.maxbeta > anyBeta) anyBeta = t.maxbeta; }
        if (mRF > wRF) { wRF = mRF; memcpy(wA, A, sizeof A); } if (mTri > bestTri) bestTri = mTri; if (mBeta > bestBeta) bestBeta = mBeta; }
      int i = s - 1; while (i >= 1 && idx[i] == M - s + i) i--; if (i < 1) break;
      idx[i]++; for (int j = i + 1; j < s; j++) idx[j] = idx[j - 1] + 1;
    }
    if (nv) { printf("s=%d M=%ld valid=%ld | max_set min_b(r+f)=%.4f | max triple: any anchor %.4f, best anchor %.4f | max beta: any anchor %.4f, best anchor %.4f | worst(r+f) set:",
                     s, M, nv, wRF, anyTri, bestTri, anyBeta, bestBeta); for (int i = 0; i < s; i++) printf(" %ld", wA[i]); printf("\n"); }
    fflush(stdout); free(sum); free(Bl); free(inB); free(inS);
  }
}
