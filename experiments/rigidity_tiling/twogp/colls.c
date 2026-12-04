/* Collision census for the Cauchy-Schwarz route.  Input: s M a_1..a_s [anchor index or -1 = all].
   For each anchor b: D = A - b \ {0}, edges (S, x) with x ∉ S, endpoint Σ(S) - x.
   Counts colliding pairs by type: one-sided, two-sided with layer gap g = ||S1|-|S2||, split by
   whether the endpoint lies in Y (outside Σ(D)) or inside.
   Reports per anchor: E (edges into Y), Q_true = Σ_{y∈Y} deg², the true CS ratio
   1 + E²/Q_true/2^m, and the ratio with Q' = E + 2(one_all + two_{g<=1,all} + two_{g>=2,Y}). */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
int main(int argc, char **argv) {
  int s = atoi(argv[1]); long M = atol(argv[2]); long A[64];
  for (int i = 0; i < s; i++) A[i] = atol(argv[3 + i]);
  int which = argc > 3 + s ? atoi(argv[3 + s]) : -1;
  int m = s - 1; long N = 1L << m;
  long *sum = malloc(N * sizeof(long)); uint8_t *inS = calloc(M, 1);
  int *cnt = calloc(M + 1, sizeof(int)); int *start = calloc(M + 1, sizeof(int));
  uint32_t *eS = malloc(sizeof(uint32_t) * N * m); uint8_t *eX = malloc(N * m);
  for (int b = 0; b < s; b++) {
    if (which >= 0 && b != which) continue;
    long D[64]; int k = 0;
    for (int i = 0; i < s; i++) if (i != b) D[k++] = ((A[i] - A[b]) % M + M) % M;
    memset(inS, 0, M); sum[0] = 0;
    for (long mask = 1; mask < N; mask++) { long low = mask & -mask; int i = __builtin_ctzl(low); sum[mask] = (sum[mask ^ low] + D[i]) % M; }
    for (long mask = 0; mask < N; mask++) inS[sum[mask]] = 1;
    memset(cnt, 0, (M + 1) * sizeof(int));
    long ne = 0;
    for (long mask = 0; mask < N; mask++) for (int i = 0; i < m; i++) if (!(mask >> i & 1)) { long y = (sum[mask] - D[i] + M) % M; cnt[y]++; ne++; }
    start[0] = 0; for (long y = 0; y < M; y++) start[y + 1] = start[y] + cnt[y];
    memset(cnt, 0, (M + 1) * sizeof(int));
    for (long mask = 0; mask < N; mask++) for (int i = 0; i < m; i++) if (!(mask >> i & 1)) {
      long y = (sum[mask] - D[i] + M) % M; long p = start[y] + cnt[y]++; eS[p] = mask; eX[p] = i; }
    long E = 0, Qt = 0, one_all = 0, two_le1_all = 0, two_ge2_Y = 0, Ysize = 0, fall = 0;
    long gapY[64] = {0};
    for (long y = 0; y < M; y++) {
      int d = start[y + 1] - start[y]; if (!d) continue;
      int inside = inS[y];
      if (inside) fall += d; else { E += d; Qt += (long)d * d; Ysize++; }
      for (int p = start[y]; p < start[y + 1]; p++) for (int q = p + 1; q < start[y + 1]; q++) {
        uint32_t S1 = eS[p], S2 = eS[q]; int x1 = eX[p], x2 = eX[q];
        int a = S1 >> x2 & 1, c = S2 >> x1 & 1;
        if (a != c) one_all++;
        else if (a && c) {
          int g = abs(__builtin_popcount(S1) - __builtin_popcount(S2));
          if (g <= 1) two_le1_all++;
          else if (!inside) { two_ge2_Y++; }
          if (!inside) gapY[g]++;
        }
      }
    }
    double h = (double)N;
    double cs_true = 1 + (double)E * E / Qt / h;
    double Qp = E + 2.0 * (one_all + two_le1_all + two_ge2_Y);
    double cs_rev = 1 + (double)E * E / Qp / h;
    printf("anchor %d: |U|/2^m=%.4f  fallback=%.4f  CS(true)=%.4f  CS(identities+gap>=2)=%.4f  "
           "pairs: one(all)=%ld two<=1(all)=%ld two>=2(Y)=%ld  gap histogram in Y:", b, 1 + Ysize / h,
           (double)fall / ne, cs_true, cs_rev, one_all, two_le1_all, two_ge2_Y);
    for (int g = 0; g < m; g++) if (gapY[g]) printf(" %d:%ld", g, gapY[g]);
    printf("\n"); fflush(stdout);
  }
}
