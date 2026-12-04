/* Round-4 check: layered forced-inner subtraction.  Input: s M a_1..a_s anchor.
   Endpoint of edge (S, x), x ∉ S, is Σ(S) - x.  Inner endpoints lie in Σ(D) and are Σ(T) for a unique T.
   Q = Σ_y d(y)^2 = (E + F) + 2C.   Q_Y = Q - Q_in.
   Bounds on Q_in: global F^2/N (round 3), layered Σ_k F_k^2 / C(m,k), layered integer
   Σ_k (n_k - r_k) q_k^2 + r_k (q_k + 1)^2.   CS ratio printed as 1 + E^2 / (Q_Y bound) / N. */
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
  long *sum = malloc(N * sizeof(long)); int *who = malloc(M * sizeof(int));
  for (long y = 0; y < M; y++) who[y] = -1;
  sum[0] = 0;
  for (long mask = 1; mask < N; mask++) { long low = mask & -mask; int i = __builtin_ctzl(low); sum[mask] = (sum[mask ^ low] + D[i]) % M; }
  for (long mask = 0; mask < N; mask++) { if (who[sum[mask]] >= 0) { printf("subset sums not distinct\n"); return 1; } who[sum[mask]] = (int)mask; }
  long *d = calloc(M, sizeof(long));
  for (long mask = 0; mask < N; mask++) for (int i = 0; i < m; i++) if (!(mask >> i & 1)) d[(sum[mask] - D[i] + M) % M]++;
  double E = 0, F = 0, C = 0, QY = 0, Qin = 0, Fk[64] = {0}; double nk[64];
  double (*Fki)[64] = calloc(64, sizeof *Fki);
  nk[0] = 1; for (int j = 1; j <= m; j++) nk[j] = nk[j - 1] * (m - j + 1) / j;
  for (long y = 0; y < M; y++) {
    double t = d[y]; if (!t) continue; C += t * (t - 1) / 2;
    if (who[y] >= 0) { F += t; Qin += t * t; int kk = __builtin_popcount(who[y]); Fk[kk] += t; for (int i = 0; i < m; i++) if (who[y] >> i & 1) Fki[kk][i] += t; } else { E += t; QY += t * t; }
  }
  double h = N, glob = F * F / h - F, lay = -F, layI = -F;
  if (glob < 0) glob = 0;
  for (int j = 0; j <= m; j++) {
    lay += Fk[j] * Fk[j] / nk[j];
    double q = (double)(long)(Fk[j] / nk[j]), r = Fk[j] - q * nk[j];
    layI += (nk[j] - r) * q * q + r * (q + 1) * (q + 1);
  }
  /* first-order Johnson projection (reviewer 5a): Q_in,k >= F_k^2/n_k + m(m-1)/(n_k k(m-k)) Σ_i B_ki^2;
     per layer also >= integer bound and >= F_k; 'best' takes the max of the three per layer */
  double proj = -F, best = -F;
  for (int j = 0; j <= m; j++) {
    double p = Fk[j] * Fk[j] / nk[j];
    if (j >= 1 && j <= m - 1) { double sb = 0; for (int i = 0; i < m; i++) { double B = Fki[j][i] - (double)j / m * Fk[j]; sb += B * B; }
      p += (double)m * (m - 1) / (nk[j] * j * (m - j)) * sb; }
    double q = (double)(long)(Fk[j] / nk[j]), r = Fk[j] - q * nk[j], in = (nk[j] - r) * q * q + r * (q + 1) * (q + 1);
    proj += p; best += (p > in ? p : in) > Fk[j] ? (p > in ? p : in) : Fk[j];
  }
  if (proj < 0) proj = 0;
  if (lay < 0) lay = 0;
  double base = E + 2 * C;
  double f = F / (m * h / 2), twoCN = 2 * C / h, ffree = m * m / 6.0 - m / 2.0;
  printf("s=%2d M=%ld b=%d f=%.4f 2C/N=%.3f (m^2/6-m/2=%.3f) | CS true %.4f  all-pairs %.4f  global %.4f  layered %.4f  layered+int %.4f  proj %.4f  proj|int %.4f  [Q_in true %.4f]\n",
         s, M, b, f, twoCN, ffree, 1 + E * E / QY / h, 1 + E * E / base / h, 1 + E * E / (base - glob) / h,
         1 + E * E / (base - lay) / h, 1 + E * E / (base - layI) / h, 1 + E * E / (base - proj) / h, 1 + E * E / (base - best) / h, 1 + E * E / (base - (Qin - F)) / h);
  {
    uint8_t *inB = calloc(M, 1); long Q = N / 4; double sumr = 0, maxr = 0, sumb = 0, maxb = 0, sum1 = 0, Ctot = 0; long viol = 0;
    long *Bl = malloc(Q * sizeof(long));
    for (int x = 0; x < m; x++) for (int y = x + 1; y < m; y++) {
      long cnt = 0;
      for (long mask = 0; mask < N; mask++) if (!(mask >> x & 1) && !(mask >> y & 1)) { Bl[cnt++] = sum[mask]; inB[sum[mask]] = 1; }
      long t1 = ((2 * D[x] - D[y]) % M + M) % M, t2 = ((D[x] - 2 * D[y]) % M + 2 * M) % M, t3 = ((2 * D[x] - 2 * D[y]) % M + 2 * M) % M, t0 = ((D[x] - D[y]) % M + M) % M;
      long r0 = 0, r1 = 0, r2 = 0, r3 = 0;
      for (long i = 0; i < cnt; i++) { long b = Bl[i];
        r0 += inB[(b - t0 + M) % M]; r1 += inB[(b - t1 + M) % M]; r2 += inB[(b - t2 + M) % M]; r3 += inB[(b - t3 + M) % M]; }
      if (r0) viol++;
      double c = (double)(r1 + r2 + r3) / Q; sumr += c; if (c > maxr) maxr = c; if (c > 1) viol++;
      double bb = (double)r3 / Q; sumb += bb; if (bb > maxb) maxb = bb; sum1 += (double)(r1 + r2) / Q; Ctot += r1 + r2 + r3;
      for (long i = 0; i < cnt; i++) inB[Bl[i]] = 0;
    }
    double P = m * (m - 1) / 2.0, cap = P * Q;
    double allowG = (2 * E * E / h - E - F + (glob + F)) / 2, allowP = (2 * E * E / h - E - F + (proj + F)) / 2;
    printf("   pairs: C check %s (sum %.0f vs C %.0f), lemma violations %ld | C_xy/(N/4): avg %.4f max %.4f | two-sided beta avg %.4f max %.4f | one-sided avg %.4f"
           " | allowed avg ratio: global %.4f, proj %.4f, f-free %.4f\n",
           Ctot == C ? "ok" : "MISMATCH", Ctot, C, viol, sumr / P, maxr, sumb / P, maxb, sum1 / P, allowG / cap, allowP / cap, (1 - (m / 3.0 + 1) / (m - 1)));
  }
  return 0;
}
