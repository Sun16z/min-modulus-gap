/* Modulo M = 2^s - 1: all valid s-sets containing the chain {1, 2, ..., 2^(L-1)}.
   Reports how many there are and how many are NOT affine images of the binary set.
   Usage: chain_complete s L [print]
   Validity is checked incrementally (exact): adding x to a valid prefix P (size m, sum T)
   keeps validity iff no multiset with t != 1 copies of x and m+1-t elements of P sums to T + x. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
typedef uint64_t u64;
#define MAXW 33
#define MAXS 14
static int s, M, W, L, PRINT;
static long long found, nonbin, nodes;
static int A[MAXS];
typedef struct { u64 w[MAXW]; } BS;
static inline int get(const BS *b, int r) { return (b->w[r >> 6] >> (r & 63)) & 1; }
static void clr(BS *b) { memset(b, 0, sizeof(u64) * W); }
/* dst |= rot(src, k): bit r -> (r + k) mod M */
static void or_rot(BS *dst, const BS *src, int k) {
  if (k == 0) { for (int i = 0; i < W; i++) dst->w[i] |= src->w[i]; return; }
  /* bits r < M-k move up by k; bits r >= M-k wrap to r-(M-k) */
  int sh = k;
  for (int i = W - 1; i >= 0; i--) { /* shift left by sh */
    int q = sh >> 6, o = sh & 63; u64 v = 0;
    int j = i - q;
    if (j >= 0) { v = src->w[j] << o; if (o && j - 1 >= 0) v |= src->w[j - 1] >> (64 - o); }
    dst->w[i] |= v; }
  int sr = M - k; /* shift right by sr */
  for (int i = 0; i < W; i++) { int q = sr >> 6, o = sr & 63; u64 v = 0; int j = i + q;
    if (j < W) { v = src->w[j] >> o; if (o && j + 1 < W) v |= src->w[j + 1] << (64 - o); }
    dst->w[i] |= v; }
  /* mask to M bits */
  int last = M - 1; dst->w[last >> 6] &= (((last & 63) == 63) ? ~0ULL : ((1ULL << ((last & 63) + 1)) - 1));
  for (int i = (last >> 6) + 1; i < W; i++) dst->w[i] = 0;
}
static int in_chain(int x) { for (int i = 0; i < L; i++) if (A[i] == x) return 1; return 0; }
static int rival(int m, int T, int x, BS *sig) {
  for (int t = 0; t <= m + 1; t++) { if (t == 1) continue;
    long r = ((long)T + x - (long)t * x) % M; if (r < 0) r += M;
    if (get(&sig[m + 1 - t], (int)r)) return 1; }
  return 0; }
static void extend(BS *sig, int x, BS *nw) {
  for (int j = 0; j <= s; j++) { clr(&nw[j]); for (int t = 0; t <= j; t++) or_rot(&nw[j], &sig[j - t], (int)(((long)t * x) % M)); } }
static int is_binary(void) {
  for (int t = 0; t < M; t++) { int B[MAXS], ok = 1;
    for (int i = 0; i < s; i++) { B[i] = (A[i] - t + M) % M; if (B[i] == 0) { ok = 0; break; } }
    if (!ok) continue;
    for (int i = 0; i < s && ok; i++) { int d = (2 * B[i]) % M, hit = 0; for (int j = 0; j < s; j++) if (B[j] == d) hit = 1; if (!hit) ok = 0; }
    if (!ok) continue;
    /* doubling-closed, no 0: single orbit of size s? orbit of B[0] */
    int x = B[0], len = 0; do { x = (2 * x) % M; len++; } while (x != B[0]);
    if (len == s) return 1; }
  return 0; }
static void dfs(int m, int last, int T, BS *sig) {
  BS nw[MAXS + 1];
  for (int x = last + 1; x < M; x++) { if (in_chain(x)) continue; nodes++;
    if (rival(m, T, x, sig)) continue;
    A[m] = x;
    if (m + 1 == s) { found++; int b = is_binary(); if (!b) nonbin++;
      if (PRINT || !b) { printf("  %s {", b ? "bin" : "NONBIN"); for (int i = 0; i < s; i++) printf("%d%s", A[i], i + 1 < s ? ", " : "}\n"); }
      continue; }
    extend(sig, x, nw); dfs(m + 1, x, (T + x) % M, nw); } }
int main(int argc, char **argv) {
  s = atoi(argv[1]); L = atoi(argv[2]); PRINT = argc > 3; M = (1 << s) - 1; W = (M + 63) / 64;
  if (W > MAXW || s > MAXS) { fprintf(stderr, "too big\n"); return 1; }
  BS sig[MAXS + 1], nw[MAXS + 1];
  for (int j = 0; j <= s; j++) { clr(&sig[j]); sig[j].w[0] = 1; } /* empty prefix: only sum 0 (padding not allowed: sig_j for j>0 must be empty) */
  for (int j = 1; j <= s; j++) clr(&sig[j]);
  int T = 0;
  for (int i = 0; i < L; i++) { int x = 1 << i; A[i] = x;
    if (rival(i, T, x, sig)) { printf("chain itself invalid\n"); return 0; }
    extend(sig, x, nw); memcpy(sig, nw, sizeof(BS) * (s + 1)); T = (T + x) % M; }
  dfs(L, -1, T, sig);
  printf("s=%d M=%d L=%d: valid completions=%lld non-binary=%lld nodes=%lld\n", s, M, L, found, nonbin, nodes);
}
