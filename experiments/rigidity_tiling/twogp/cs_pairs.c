/* Exhaustive: every valid s-set A ∋ 0 of Z/M (M odd in [lo, hi]); for each, best anchor's CS ratio
   under the global and the layered(+integer) forced-inner bounds (see toolC.c).  Prints the worst set. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static int s, m; static long M;
static int valid(long *A) {           /* no multiset T ≠ A of size s with ΣT ≡ ΣA */
  long tot = 0; for (int i = 0; i < s; i++) tot += A[i]; tot %= M;
  int c[16] = {0}; c[0] = s;           /* enumerate count vectors (c_0..c_{s-1}) summing to s */
  for (;;) {
    long t = 0; int all1 = 1; for (int i = 0; i < s; i++) { t += c[i] * A[i]; if (c[i] != 1) all1 = 0; }
    if (!all1 && t % M == tot) return 0;
    int i = s - 2; while (i >= 0 && c[i] == 0) i--; if (i < 0) break;
    c[i]--; int rest = c[s - 1]; c[s - 1] = 0; c[i + 1] = rest + 1;
  }
  return 1;
}
/* pair statistics for one anchor: avg and max over pairs of C_xy/(N/4); also which pair is max */
static void pairs(long *A, int b, double *avg, double *mx) {
  long D[16]; int k = 0; long N = 1L << m, Q = N / 4;
  for (int i = 0; i < s; i++) if (i != b) D[k++] = ((A[i] - A[b]) % M + M) % M;
  static long sum[1 << 15]; static unsigned char inB[1 << 16]; static long Bl[1 << 13];
  sum[0] = 0;
  for (long x = 1; x < N; x++) { long low = x & -x; sum[x] = (sum[x ^ low] + D[__builtin_ctzl(low)]) % M; }
  double sr = 0, mr = 0;
  for (int x = 0; x < m; x++) for (int y = x + 1; y < m; y++) {
    long cnt = 0;
    for (long mask = 0; mask < N; mask++) if (!(mask >> x & 1) && !(mask >> y & 1)) { Bl[cnt++] = sum[mask]; inB[sum[mask]] = 1; }
    long ts[3] = { ((2*D[x]-D[y]) % M + M) % M, ((D[x]-2*D[y]) % M + 2*M) % M, ((2*D[x]-2*D[y]) % M + 2*M) % M };
    long r = 0;
    for (long i = 0; i < cnt; i++) for (int j = 0; j < 3; j++) r += inB[(Bl[i] - ts[j] + M) % M];
    for (long i = 0; i < cnt; i++) inB[Bl[i]] = 0;
    double c = (double)r / Q; sr += c; if (c > mr) mr = c;
  }
  *avg = sr / (m * (m - 1) / 2.0); *mx = mr;
}
int main(int argc, char **argv) {
  s = atoi(argv[1]); m = s - 1; long lo = atol(argv[2]), hi = atol(argv[3]);
  for (M = lo | 1; M <= hi; M += 2) {
    long A[16]; A[0] = 0; int idx[16]; long nvalid = 0; double worstAvg = 0, worstMax = 0, maxPair = 0; long wA[16];
    for (int i = 1; i < s; i++) idx[i] = i;
    for (;;) {
      for (int i = 1; i < s; i++) A[i] = idx[i];
      if (valid(A)) { nvalid++; double bestAvg = 9, bestMax = 9;
        for (int b = 0; b < s; b++) { double a, x; pairs(A, b, &a, &x); if (a < bestAvg) bestAvg = a; if (x < bestMax) bestMax = x; if (x > maxPair) maxPair = x; }
        if (bestAvg > worstAvg) { worstAvg = bestAvg; memcpy(wA, A, sizeof A); } if (bestMax > worstMax) worstMax = bestMax; }
      int i = s - 1; while (i >= 1 && idx[i] == M - s + i) i--; if (i < 1) break;
      idx[i]++; for (int j = i + 1; j < s; j++) idx[j] = idx[j - 1] + 1;
    }
    if (nvalid) { printf("s=%d M=%ld valid=%ld  worst(best-anchor avg ratio)=%.4f  worst(best-anchor max pair)=%.4f  max pair anywhere=%.4f  worst set:", s, M, nvalid, worstAvg, worstMax, maxPair);
      for (int i = 0; i < s; i++) printf(" %ld", wA[i]); printf("\n"); } else printf("s=%d M=%ld no valid sets\n", s, M);
    fflush(stdout);
  }
}
