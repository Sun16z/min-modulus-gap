/* Exhaustive check of unions of at most two doubling progressions modulo M.
   A = P ∪ Q,  P = g*{1,2,...,2^(a-1)} (g | M, after translation/unit scaling),
               Q = c + u*{1,2,...,2^(b-1)},  a + b = s, a >= b >= 0.
   Every union of two doubling progressions is an affine image (x -> v x + t, v a unit)
   of such a set, because P = c1 + u1*{2^i} can be translated to u1*{2^i} and u1 scaled
   to gcd(u1, M).
   Validity: the number of size-s multisets over A with sum = ΣA (mod M) is exactly 1.
   Usage: twogp s M   -> prints "s M checked valid" and each valid set. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>

static int s, M;
static int *stamp2, *cnt2, *stamp3, *cnt3, epoch = 0;
static uint8_t *dp; /* (s+1) * M counts capped at 2 */

static int fullvalid(const int *A) {
  long tot = 0; for (int i = 0; i < s; i++) tot += A[i];
  int target = (int)(tot % M);
  memset(dp, 0, (size_t)(s + 1) * M);
  dp[0] = 1;
  for (int i = 0; i < s; i++) {
    int x = A[i];
    for (int k = 1; k <= s; k++) {
      uint8_t *cur = dp + (size_t)k * M, *prev = dp + (size_t)(k - 1) * M;
      for (int r = 0; r < M; r++) {
        int pr = r - x; if (pr < 0) pr += M;
        int v = cur[r] + prev[pr];
        cur[r] = v > 2 ? 2 : (uint8_t)v;
      }
    }
  }
  return dp[(size_t)s * M + target] == 1;
}

static int quick(const int *A) {
  /* size-2: every 2-subset sum must be hit by exactly one 2-multiset */
  epoch++;
  for (int i = 0; i < s; i++) for (int j = i; j < s; j++) {
    int v = A[i] + A[j]; if (v >= M) v -= M;
    if (stamp2[v] != epoch) { stamp2[v] = epoch; cnt2[v] = 0; }
    cnt2[v]++;
  }
  for (int i = 0; i < s; i++) for (int j = i + 1; j < s; j++) {
    int v = A[i] + A[j]; if (v >= M) v -= M;
    if (cnt2[v] > 1) return 0;
  }
  /* size-3 */
  for (int i = 0; i < s; i++) for (int j = i; j < s; j++) for (int k = j; k < s; k++) {
    int v = (A[i] + A[j] + A[k]) % M;
    if (stamp3[v] != epoch) { stamp3[v] = epoch; cnt3[v] = 0; }
    cnt3[v]++;
  }
  for (int i = 0; i < s; i++) for (int j = i + 1; j < s; j++) for (int k = j + 1; k < s; k++) {
    int v = (A[i] + A[j] + A[k]) % M;
    if (cnt3[v] > 1) return 0;
  }
  return 1;
}

static int distinct(const int *A, int n) {
  for (int i = 0; i < n; i++) for (int j = i + 1; j < n; j++) if (A[i] == A[j]) return 0;
  return 1;
}

int main(int argc, char **argv) {
  s = atoi(argv[1]); M = atoi(argv[2]);
  stamp2 = calloc(M, sizeof(int)); cnt2 = calloc(M, sizeof(int));
  stamp3 = calloc(M, sizeof(int)); cnt3 = calloc(M, sizeof(int));
  dp = malloc((size_t)(s + 1) * M);
  long checked = 0, nvalid = 0, passq = 0;
  int A[64];
  for (int a = (s + 1) / 2; a <= s; a++) {
    int b = s - a;
    for (int g = 1; g < M; g++) {
      if (M % g) continue;
      long p = g % M;
      for (int i = 0; i < a; i++) { A[i] = (int)p; p = (p * 2) % M; }
      if (!distinct(A, a)) continue; /* the first progression must have distinct terms */
      int ulo = 1, uhi = M - 1;
      if (b <= 1) { ulo = 1; uhi = 1; }
      for (int u = ulo; u <= uhi; u++) {
        for (int c = 0; c < M; c++) {
          if (b == 0 && c > 0) break;
          long q = (c + (long)u) % M;
          for (int j = 0; j < b; j++) { A[a + j] = (int)q; q = (c + (long)u * (1L << (j + 1))) % M; }
          if (!distinct(A, s)) continue;
          checked++;
          if (!quick(A)) continue;
          passq++;
          if (getenv("SHOWPASS") && passq <= 5) { printf("PASSQ a=%d b=%d g=%d u=%d c=%d :", a, b, g, u, c); for (int i = 0; i < s; i++) printf(" %d", A[i]); printf("\n"); }
          if (fullvalid(A)) {
            nvalid++;
            printf("VALID s=%d M=%d a=%d b=%d g=%d u=%d c=%d :", s, M, a, b, g, u, c);
            for (int i = 0; i < s; i++) printf(" %d", A[i]);
            printf("\n");
          }
        }
      }
    }
  }
  printf("s=%d M=%d checked=%ld passquick=%ld valid=%ld\n", s, M, checked, passq, nvalid);
  return 0;
}
