/* Modulo M = 2^s - 1: s-sets containing {0, 1} that are "c-capped valid":
   the only size-s multiset with every multiplicity <= c and sum = sum(A) is A itself.
   (c = s gives ordinary validity.)  Reports how many such sets are not affine-binary.
   Usage: capped s c */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#define MAXS 12
static int s, M, C; static long long found, nonbin, nodes;
static int A[MAXS];
static int is_binary(void) {
  for (int t = 0; t < M; t++) { int B[MAXS], ok = 1;
    for (int i = 0; i < s; i++) { B[i] = (A[i] - t + M) % M; if (B[i] == 0) { ok = 0; break; } }
    if (!ok) continue;
    for (int i = 0; i < s && ok; i++) { int d = (2 * B[i]) % M, hit = 0; for (int j = 0; j < s; j++) if (B[j] == d) hit = 1; if (!hit) ok = 0; }
    if (!ok) continue;
    int x = B[0], len = 0; do { x = (2 * x) % M; len++; } while (x != B[0]);
    if (len == s) return 1; }
  return 0; }
/* dp[k*M + r] saturating at 2 */
static void dfs(int m, int last, int T, uint8_t *dp) {
  uint8_t *nw = malloc((size_t)(s + 1) * M);
  for (int x = last + 1; x < M; x++) { nodes++;
    memset(nw, 0, (size_t)(s + 1) * M);
    for (int k = 0; k <= s; k++) for (int t = 0; t <= C && t <= k; t++) {
      int sh = (int)(((long)t * x) % M); uint8_t *src = dp + (size_t)(k - t) * M, *dst = nw + (size_t)k * M;
      for (int r = 0; r < M; r++) { int v = dst[(r + sh) % M] + src[r]; dst[(r + sh) % M] = v > 2 ? 2 : v; } }
    int T2 = (T + x) % M;
    if (nw[(size_t)(m + 1) * M + T2] != 1) continue; /* prefix of size m+1 has a capped rival */
    A[m] = x;
    if (m + 1 == s) { found++; if (!is_binary()) { nonbin++; printf("  NONBIN {"); for (int i = 0; i < s; i++) printf("%d%s", A[i], i + 1 < s ? ", " : "}\n"); } continue; }
    dfs(m + 1, x, T2, nw); }
  free(nw); }
int main(int argc, char **argv) {
  s = atoi(argv[1]); C = atoi(argv[2]); M = (1 << s) - 1;
  uint8_t *dp = calloc((size_t)(s + 1) * M, 1); dp[0] = 1;
  /* add 0 and 1 */
  int pre[2] = {0, 1}; int T = 0;
  for (int i = 0; i < 2; i++) { int x = pre[i]; uint8_t *nw = calloc((size_t)(s + 1) * M, 1);
    for (int k = 0; k <= s; k++) for (int t = 0; t <= C && t <= k; t++) { int sh = (int)(((long)t * x) % M);
      for (int r = 0; r < M; r++) { int v = nw[(size_t)k * M + (r + sh) % M] + dp[(size_t)(k - t) * M + r]; nw[(size_t)k * M + (r + sh) % M] = v > 2 ? 2 : v; } }
    free(dp); dp = nw; A[i] = x; T = (T + x) % M; }
  dfs(2, 1, T, dp);
  printf("s=%d M=%d cap=%d: capped-valid sets with {0,1}: %lld, non-binary: %lld, nodes=%lld\n", s, M, C, found, nonbin, nodes);
}
