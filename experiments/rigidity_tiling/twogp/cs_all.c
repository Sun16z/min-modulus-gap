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
static double cs(long *A, int b, int mode) {
  long D[16]; int k = 0; long N = 1L << m;
  for (int i = 0; i < s; i++) if (i != b) D[k++] = ((A[i] - A[b]) % M + M) % M;
  static long sum[1 << 15]; static int who[1 << 16]; static long d[1 << 16];
  for (long y = 0; y < M; y++) { who[y] = -1; d[y] = 0; }
  sum[0] = 0;
  for (long x = 1; x < N; x++) { long low = x & -x; sum[x] = (sum[x ^ low] + D[__builtin_ctzl(low)]) % M; }
  for (long x = 0; x < N; x++) who[sum[x]] = (int)x;
  for (long x = 0; x < N; x++) for (int i = 0; i < m; i++) if (!(x >> i & 1)) d[(sum[x] - D[i] + M) % M]++;
  double E = 0, F = 0, C = 0, Fk[16] = {0}, nk[16]; nk[0] = 1;
  for (int j = 1; j <= m; j++) nk[j] = nk[j - 1] * (m - j + 1) / j;
  for (long y = 0; y < M; y++) { double t = d[y]; if (!t) continue; C += t * (t - 1) / 2;
    if (who[y] >= 0) { F += t; Fk[__builtin_popcount(who[y])] += t; } else E += t; }
  double sub;
  if (mode == 0) { sub = F * F / N - F; if (sub < 0) sub = 0; }
  else { sub = -F; for (int j = 0; j <= m; j++) { double q = (double)(long)(Fk[j] / nk[j]), r = Fk[j] - q * nk[j];
      sub += mode == 1 ? Fk[j] * Fk[j] / nk[j] : (nk[j] - r) * q * q + r * (q + 1) * (q + 1); }
    if (sub < 0) sub = 0; }
  return 1 + E * E / (E + 2 * C - sub) / N;
}
int main(int argc, char **argv) {
  s = atoi(argv[1]); m = s - 1; long lo = atol(argv[2]), hi = atol(argv[3]);
  for (M = lo | 1; M <= hi; M += 2) {
    long A[16]; A[0] = 0; int idx[16]; long nvalid = 0; double worst[3] = {9, 9, 9}; long wA[3][16];
    for (int i = 1; i < s; i++) idx[i] = i;
    for (;;) {
      for (int i = 1; i < s; i++) A[i] = idx[i];
      if (valid(A)) { nvalid++;
        for (int mode = 0; mode < 3; mode++) { double best = 0;
          for (int b = 0; b < s; b++) { double v = cs(A, b, mode); if (v > best) best = v; }
          if (best < worst[mode]) { worst[mode] = best; memcpy(wA[mode], A, sizeof A); } } }
      int i = s - 1; while (i >= 1 && idx[i] == M - s + i) i--; if (i < 1) break;
      idx[i]++; for (int j = i + 1; j < s; j++) idx[j] = idx[j - 1] + 1;
    }
    if (nvalid) { printf("s=%d M=%ld valid(with 0)=%ld  worst best-anchor CS: global %.4f layered %.4f layered+int %.4f  worst set(layered):",
      s, M, nvalid, worst[0], worst[1], worst[2]); for (int i = 0; i < s; i++) printf(" %ld", wA[1][i]); printf("\n"); }
    else printf("s=%d M=%ld no valid sets\n", s, M);
    fflush(stdout);
  }
}
