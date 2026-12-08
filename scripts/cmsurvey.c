// One-round trails through the cross-mix: max right pairs over trails, per input difference.
// Counts the four Feistel folds and the cross-mix's own fold (XORs ignored: only raises counts).
// usage: cmsurvey p mode   (mode 0: structured+small+random; 1: y-axis family only)
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
static int p, m;
static inline int64_t ab(int64_t x) { return x >= m ? x - m : m - x; }
static inline void fold(int64_t x, int64_t y, int64_t *f1, int64_t *f2) {
  int64_t A = ab(x), B = ab(y);
  *f1 = ((A * A - B * B + x) % p + p) % p;
  *f2 = (2 * A * B + y) % p;
}
static int cmp(const void *a, const void *b) {
  uint64_t x = *(const uint64_t *)a, y = *(const uint64_t *)b; return x < y ? -1 : x > y;
}
static uint64_t *buf, *buf2;
static void run(int D[4], int *best_xm, int *best_free) {
  int64_t n = 0, nf = 0;
  for (int a = 0; a < p; a++) for (int b = 0; b < p; b++) for (int c = 0; c < p; c++) for (int d = 0; d < p; d++) {
    int64_t s[4] = {a, b, c, d}, t[4] = {(a + D[0]) % p, (b + D[1]) % p, (c + D[2]) % p, (d + D[3]) % p};
    uint64_t code = 0;
    for (int j = 0; j < 4; j++) {
      int64_t f1, f2, g1, g2;
      fold(s[2], s[3], &f1, &f2); fold(t[2], t[3], &g1, &g2);
      code = code * p * p + ((g1 - f1 + p) % p) * p + (g2 - f2 + p) % p;
      int64_t na = s[2], nb = s[3], nc = (s[0] + f1) % p, nd = (s[1] + f2) % p;
      s[0] = na; s[1] = nb; s[2] = nc; s[3] = nd;
      na = t[2]; nb = t[3]; nc = (t[0] + g1) % p; nd = (t[1] + g2) % p;
      t[0] = na; t[1] = nb; t[2] = nc; t[3] = nd;
    }
    if (s[1] == t[1] && s[3] == t[3]) { buf2[nf++] = code; continue; }
    int64_t f1, f2, g1, g2;
    fold(s[1], s[3], &f1, &f2); fold(t[1], t[3], &g1, &g2);
    code = code * p * p + ((g1 - f1 + p) % p) * p + (g2 - f2 + p) % p;
    buf[n++] = code;
  }
  qsort(buf, n, 8, cmp); qsort(buf2, nf, 8, cmp);
  int run_ = 0, best = 0;
  for (int64_t i = 0; i < n; i++) { run_ = (i && buf[i] == buf[i - 1]) ? run_ + 1 : 1; if (run_ > best) best = run_; }
  *best_xm = best;
  run_ = 0; best = 0;
  for (int64_t i = 0; i < nf; i++) { run_ = (i && buf2[i] == buf2[i - 1]) ? run_ + 1 : 1; if (run_ > best) best = run_; }
  *best_free = best;
}
int main(int argc, char **argv) {
  p = atoi(argv[1]); m = p / 2; int mode = argc > 2 ? atoi(argv[2]) : 0;
  int64_t N = (int64_t)p * p * p * p;
  buf = malloc(N * 8); buf2 = malloc(N * 8);
  int bx = 0, bf = 0, Dx[4] = {0}, Df[4] = {0}; long count = 0;
  srand(12345);
  int lim = mode == 1 ? 1 : 5;
  for (int kind = 0; kind < lim; kind++) {
    int tot = kind == 4 ? 1500 : p * p;
    for (int i = 0; i < tot; i++) {
      int x = i / p, y = i % p, D[4];
      if (mode == 1 || kind == 0) { D[0] = 0; D[1] = x; D[2] = 0; D[3] = y; }
      else if (kind == 1) { D[0] = x; D[1] = y; D[2] = 0; D[3] = 0; }
      else if (kind == 2) { D[0] = x; D[1] = y; D[2] = (p - x) % p; D[3] = (p - y) % p; }
      else if (kind == 3) { D[0] = x; D[1] = 0; D[2] = y; D[3] = 0; }
      else { for (int k = 0; k < 4; k++) D[k] = rand() % p; }
      if (!D[0] && !D[1] && !D[2] && !D[3]) continue;
      int a, b; run(D, &a, &b); count++;
      if (a > bx) { bx = a; memcpy(Dx, D, sizeof D); }
      if (b > bf) { bf = b; memcpy(Df, D, sizeof D); }
    }
    fprintf(stderr, "p=%d kind %d done (%ld differences): through cross-mix max %d at (%d,%d,%d,%d); XOR-free max %d\n",
            p, kind, count, bx, Dx[0], Dx[1], Dx[2], Dx[3], bf);
  }
  printf("p=%d: %ld input differences; through the cross-mix max %d right pairs at D=(%d,%d,%d,%d); XOR-free max %d (2p=%d)\n",
         p, count, bx, Dx[0], Dx[1], Dx[2], Dx[3], bf, 2 * p);
  return 0;
}
