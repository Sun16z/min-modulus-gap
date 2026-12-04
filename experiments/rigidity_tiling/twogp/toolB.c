/* Round-3 tool B measurements.  Input: s M a_1..a_s anchor.
   For anchor b, D = A - b \ {0}.  For each v in D and U ⊆ D \ {v}:
   N(U) = #{edges (R, u) : u ∈ U, v ∉ R, |R| = |U| - 3, Σ(R) - u = Σ(U) - 2v}  (gap-2 partners).
   Reports G2 = Σ N, S2 = Σ C(N,2), C0v = Σ_v #{gap-0 two-sided colliding pairs (R1,u1),(R2,u2)
   with v ∉ R1 ∪ R2 ∪ {u1,u2}}, tightness S2 / C0v, rho = #{(v,U): N >= 1} / (m 2^(m-1)),
   share of G2 from N = 1.  Also the refined Cauchy-Schwarz with inner collisions subtracted. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
int main(int argc, char **argv) {
  int s = atoi(argv[1]); long M = atol(argv[2]); long A[64];
  for (int i = 0; i < s; i++) A[i] = atol(argv[3 + i]);
  int b = atoi(argv[3 + s]);
  int m = s - 1; long N = 1L << m; long D[64]; int k = 0;
  for (int i = 0; i < s; i++) if (i != b) D[k++] = ((A[i] - A[b]) % M + M) % M;
  long *sum = malloc(N * sizeof(long)); uint8_t *inS = calloc(M, 1);
  sum[0] = 0;
  for (long mask = 1; mask < N; mask++) { long low = mask & -mask; int i = __builtin_ctzl(low); sum[mask] = (sum[mask ^ low] + D[i]) % M; }
  for (long mask = 0; mask < N; mask++) inS[sum[mask]] = 1;
  int *cnt = calloc(M + 1, sizeof(int)), *start = calloc(M + 1, sizeof(int));
  uint32_t *eS = malloc(sizeof(uint32_t) * N * m); uint8_t *eX = malloc(N * m);
  for (long mask = 0; mask < N; mask++) for (int i = 0; i < m; i++) if (!(mask >> i & 1)) cnt[(sum[mask] - D[i] + M) % M]++;
  for (long y = 0; y < M; y++) start[y + 1] = start[y] + cnt[y];
  memset(cnt, 0, (M + 1) * sizeof(int));
  for (long mask = 0; mask < N; mask++) for (int i = 0; i < m; i++) if (!(mask >> i & 1)) {
    long y = (sum[mask] - D[i] + M) % M; long p = start[y] + cnt[y]++; eS[p] = mask; eX[p] = i; }
  /* gap-0 two-sided pairs: count per v (v outside R1 ∪ R2 ∪ {u1,u2}); also totals for refined CS */
  double C0v = 0; long Call = 0, Cin = 0, F = 0, E = 0; double QY = 0;
  for (long y = 0; y < M; y++) {
    int d = start[y + 1] - start[y]; if (!d) continue;
    if (inS[y]) F += d; else { E += d; QY += (double)d * d; }
    for (int p = start[y]; p < start[y + 1]; p++) for (int q = p + 1; q < start[y + 1]; q++) {
      Call++; if (inS[y]) Cin++;
      uint32_t R1 = eS[p], R2 = eS[q]; int u1 = eX[p], u2 = eX[q];
      if ((R1 >> u2 & 1) && (R2 >> u1 & 1) && __builtin_popcount(R1) == __builtin_popcount(R2)) {
        uint32_t used = R1 | R2 | (1u << u1) | (1u << u2);
        C0v += m - __builtin_popcount(used);
      }
    }
  }
  double G2 = 0, S2 = 0, act = 0, n1 = 0;
  for (int v = 0; v < m; v++) {
    for (long U = 0; U < N; U++) {
      if (U >> v & 1) continue;
      int sz = __builtin_popcount(U); if (sz < 3) continue;
      long y = ((sum[U] - 2 * D[v]) % M + 2 * M) % M;
      int n = 0;
      for (int p = start[y]; p < start[y + 1]; p++) {
        uint32_t R = eS[p]; int u = eX[p];
        if ((U >> u & 1) && !(R >> v & 1) && __builtin_popcount(R) == sz - 3) n++;
      }
      G2 += n; S2 += (double)n * (n - 1) / 2; if (n) act++; if (n == 1) n1++;
    }
  }
  double h = (double)N;
  double QYref = QY; /* exact; the reviewer's bound: E + 2C - max(0, F^2/N - F) for one anchor */
  double Qbound = E + 2.0 * Call - ((double)F * F / h - F > 0 ? (double)F * F / h - F : 0);
  printf("s=%d M=%ld anchor=%d: G2=%.0f  S2=%.0f  C0v=%.0f  tightness S2/C0v=%.3f  rho=%.4f  share(N=1)=%.3f  "
         "2G2/(m^2 2^(m-1))=%.4f | CS: true %.4f, all-pairs %.4f, all-pairs minus inner bound %.4f\n",
         s, M, b, G2, S2, C0v, C0v > 0 ? S2 / C0v : 0, act / (m * h / 2), n1 / (G2 > 0 ? G2 : 1),
         2 * G2 / ((double)m * m * h / 2), 1 + (double)E * E / QY / h, 1 + (double)E * E / (E + 2.0 * Call) / h,
         1 + (double)E * E / Qbound / h);
}
