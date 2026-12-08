/* affine_search.c: exhaustive search for affine subspaces of F_p^4 that a map sends
 * onto affine subspaces.
 *
 *   affine_search p table1.bin [table2.bin ...]
 *
 * Each table lists a permutation of F_p^4 as p^4 uint32 indices,
 * index = ((a*p + b)*p + c)*p + d.  For every dimension k = 1, 2, 3, every k-dimensional
 * linear subspace U (enumerated in reduced row echelon form) and every coset r + U, the
 * program maps the p^k points and tests whether the image is again an affine subspace.
 * It counts, per k:
 *   affine     the image is an affine subspace (a one-step subspace trail),
 *   invariant  ... and its direction space is U itself (an invariant subspace),
 *   fixed      ... and it is the same coset r + U.
 * A few examples are printed whenever a count is small.
 *
 * Build: gcc -O3 -fopenmp -o affine_search affine_search.c
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static int p;
static int inv_[256];

static inline int md(long x) { x %= p; return (int)(x < 0 ? x + p : x); }
static inline uint32_t ix(const int *x) { return (((uint32_t)x[0] * p + x[1]) * p + x[2]) * p + x[3]; }
static inline void dec(uint32_t i, int *y) {
    y[3] = i % p; i /= p; y[2] = i % p; i /= p; y[1] = i % p; y[0] = i / p;
}

/* A basis kept in reduced row echelon form: pivot entries 1, zero in other rows. */
typedef struct { int r; int v[4][4]; int piv[4]; } Basis;

static int reduce(const Basis *B, int *v) {          /* 1 if v is not in span(B) */
    for (int j = 0; j < B->r; j++) {
        int c = v[B->piv[j]];
        if (c) for (int q = 0; q < 4; q++) v[q] = md(v[q] - (long)c * B->v[j][q]);
    }
    for (int q = 0; q < 4; q++) if (v[q]) return 1;
    return 0;
}

static void add(Basis *B, int *v) {                   /* v already reduced, nonzero */
    int q0 = 0;
    while (!v[q0]) q0++;
    int s = inv_[v[q0]];
    for (int q = 0; q < 4; q++) v[q] = md((long)v[q] * s);
    for (int j = 0; j < B->r; j++) {
        int c = B->v[j][q0];
        if (c) for (int q = 0; q < 4; q++) B->v[j][q] = md(B->v[j][q] - (long)c * v[q]);
    }
    memcpy(B->v[B->r], v, sizeof(int) * 4);
    B->piv[B->r++] = q0;
}

/* All k-dimensional subspaces, as RREF bases. */
static Basis *subspaces(int k, long *count) {
    long cap = 1 << 20, n = 0;
    Basis *L = malloc(sizeof(Basis) * cap);
    for (int mask = 0; mask < 16; mask++) {
        if (__builtin_popcount(mask) != k) continue;
        int piv[4], r = 0;
        for (int q = 0; q < 4; q++) if (mask >> q & 1) piv[r++] = q;
        int fr[16], fc[16], nf = 0;               /* free cells (row, column) */
        for (int j = 0; j < k; j++)
            for (int q = piv[j] + 1; q < 4; q++)
                if (!(mask >> q & 1)) { fr[nf] = j; fc[nf] = q; nf++; }
        long tot = 1;
        for (int f = 0; f < nf; f++) tot *= p;
        for (long a = 0; a < tot; a++) {
            if (n == cap) { cap *= 2; L = realloc(L, sizeof(Basis) * cap); }
            Basis *B = &L[n++];
            memset(B, 0, sizeof(Basis));
            B->r = k;
            for (int j = 0; j < k; j++) { B->piv[j] = piv[j]; B->v[j][piv[j]] = 1; }
            long z = a;
            for (int f = 0; f < nf; f++) { B->v[fr[f]][fc[f]] = z % p; z /= p; }
        }
    }
    *count = n;
    return L;
}

static void search(const uint32_t *T, const char *name, int k) {
    long nsub;
    Basis *U = subspaces(k, &nsub);
    long ncos = 1;
    for (int q = 0; q < 4 - k; q++) ncos *= p;
    long n_aff = 0, n_inv = 0, n_fix = 0;
    int shown = 0;
#pragma omp parallel for schedule(dynamic, 64) reduction(+ : n_aff, n_inv, n_fix)
    for (long s = 0; s < nsub; s++) {
        const Basis *Us = &U[s];
        int freec[4], nfc = 0, ispiv[4] = {0, 0, 0, 0};
        for (int j = 0; j < k; j++) ispiv[Us->piv[j]] = 1;
        for (int q = 0; q < 4; q++) if (!ispiv[q]) freec[nfc++] = q;
        for (long c = 0; c < ncos; c++) {
            int r[4] = {0, 0, 0, 0};
            long z = c;
            for (int f = 0; f < nfc; f++) { r[freec[f]] = z % p; z /= p; }
            int y0[4], y[4], x[4], t[3] = {0, 0, 0};
            dec(T[ix(r)], y0);
            Basis V = {0};
            int ok = 1;
            for (;;) {                       /* t runs over F_p^k minus 0 */
                int j = k - 1;
                while (j >= 0 && ++t[j] == p) t[j--] = 0;
                if (j < 0) break;
                for (int q = 0; q < 4; q++) {
                    long w = r[q];
                    for (int i = 0; i < k; i++) w += (long)t[i] * Us->v[i][q];
                    x[q] = md(w);
                }
                dec(T[ix(x)], y);
                int v[4];
                for (int q = 0; q < 4; q++) v[q] = md(y[q] - y0[q]);
                if (reduce(&V, v)) {
                    if (V.r == k) { ok = 0; break; }
                    add(&V, v);
                }
            }
            if (!ok) continue;
            n_aff++;
            int same = 1;
            for (int j = 0; j < k && same; j++) {
                int u[4];
                memcpy(u, Us->v[j], sizeof u);
                if (reduce(&V, u)) same = 0;
            }
            int fixed = 0;
            if (same) {
                n_inv++;
                int w[4];
                for (int q = 0; q < 4; q++) w[q] = md(y0[q] - r[q]);
                if (!reduce(Us, w)) { n_fix++; fixed = 1; }
            }
#pragma omp critical
            if (shown < 3) {
                shown++;
                printf("    example k=%d: U =", k);
                for (int j = 0; j < k; j++) printf(" (%d,%d,%d,%d)", Us->v[j][0], Us->v[j][1], Us->v[j][2], Us->v[j][3]);
                printf(" + (%d,%d,%d,%d) -> image through (%d,%d,%d,%d) along", r[0], r[1], r[2], r[3], y0[0], y0[1], y0[2], y0[3]);
                for (int j = 0; j < V.r; j++) printf(" (%d,%d,%d,%d)", V.v[j][0], V.v[j][1], V.v[j][2], V.v[j][3]);
                printf("%s%s\n", same ? " [same directions]" : "", fixed ? " [same coset]" : "");
            }
        }
    }
    printf("  %-5s k=%d: %12ld cosets  affine %9ld  invariant %7ld  fixed %5ld\n",
           name, k, nsub * ncos, n_aff, n_inv, n_fix);
    fflush(stdout);
    free(U);
}

int main(int argc, char **argv) {
    if (argc < 3) { fprintf(stderr, "usage: %s p table.bin ...\n", argv[0]); return 1; }
    p = atoi(argv[1]);
    for (int a = 1; a < p; a++)
        for (int b = 1; b < p; b++) if (a * b % p == 1) inv_[a] = b;
    long n = (long)p * p * p * p;
    uint32_t *T = malloc(sizeof(uint32_t) * n);
    for (int f = 2; f < argc; f++) {
        FILE *fp = fopen(argv[f], "rb");
        if (!fp || fread(T, sizeof(uint32_t), n, fp) != (size_t)n) { fprintf(stderr, "bad table %s\n", argv[f]); return 1; }
        fclose(fp);
        const char *name = strrchr(argv[f], '_');
        char nm[32];
        snprintf(nm, sizeof nm, "%s", name ? name + 1 : argv[f]);
        char *dot = strchr(nm, '.');
        if (dot) *dot = 0;
        for (int k = 1; k <= 3; k++) search(T, nm, k);
    }
    return 0;
}
