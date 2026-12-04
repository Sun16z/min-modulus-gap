/* Modulo M = 2^s - 1: all pairs {y, z} such that {1, 2, ..., 2^(s-3)} ∪ {y, z} is a valid s-set.
   Usage: chain_free2 s [k]   (k = number of chain points, default s-2) */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
static int s, M; static uint8_t *dp;
static int valid(const int *A) {
  long tot = 0; for (int i = 0; i < s; i++) tot += A[i];
  int target = tot % M;
  memset(dp, 0, (size_t)(s + 1) * M); dp[0] = 1;
  for (int i = 0; i < s; i++) { int x = A[i];
    for (int k = 1; k <= s; k++) { uint8_t *cur = dp + (size_t)k * M, *prev = dp + (size_t)(k - 1) * M;
      for (int r = 0; r < M; r++) { int pr = r - x; if (pr < 0) pr += M; int v = cur[r] + prev[pr]; cur[r] = v > 2 ? 2 : v; } } }
  return dp[(size_t)s * M + target] == 1;
}
int main(int argc, char **argv) {
  s = atoi(argv[1]); M = (1 << s) - 1; int k = argc > 2 ? atoi(argv[2]) : s - 2;
  dp = malloc((size_t)(s + 1) * M);
  /* reach[r] = 1 if r is a sum of exactly j chain elements for some j; quick filter:
     the multiset of s chain elements must not hit the target */
  uint8_t *ex = calloc(M, 1); /* exact-s sums of the chain alone */
  uint8_t *cur = calloc(M, 1), *nxt = calloc(M, 1); cur[0] = 1;
  for (int t = 0; t < s; t++) { memset(nxt, 0, M);
    for (int r = 0; r < M; r++) if (cur[r]) for (int i = 0; i < k; i++) nxt[(r + (1 << i)) % M] = 1;
    memcpy(cur, nxt, M); }
  memcpy(ex, cur, M);
  int A[64]; for (int i = 0; i < k; i++) A[i] = 1 << i;
  long chainsum = (1L << k) - 1; long n = 0;
  if (k == s - 2) {
    for (int y = 0; y < M; y++) { int iny = 0; for (int i = 0; i < k; i++) if (A[i] == y) iny = 1; if (iny) continue;
      for (int z = y + 1; z < M; z++) { int inz = 0; for (int i = 0; i < k; i++) if (A[i] == z) inz = 1; if (inz) continue;
        int t = (int)((chainsum + y + z) % M);
        if (ex[t]) continue; /* s chain elements already hit the target */
        A[k] = y; A[k + 1] = z;
        if (valid(A)) { n++; printf("  {y,z} = {%d, %d}\n", y, z); } } }
  }
  printf("s=%d M=%d chain points=%d: valid completions=%ld\n", s, M, k, n);
}
