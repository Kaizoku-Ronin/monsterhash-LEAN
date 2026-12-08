/*
 * Claim L1 on the special lines, exhaustively, at a small prime p = 3 (mod 4) with 16 | p + 1.
 *
 * Theorem K (lines, ShapeLine.lean) proves L1 for every line whose (c, d)-direction zeta has
 * zeta^16 outside F_p, or whose (c, d) is fixed and whose (a, b)-direction eta has eta^8 outside
 * F_p.  This program checks the rest: every line with
 *   A: (c, d)-direction one of the 16 slopes with zeta^16 in F_p, any (a, b)-direction, or
 *   B: (c, d) fixed and (a, b)-direction one of the 8 slopes with eta^8 in F_p.
 * L1 fails on a line when some nonzero mu1 a' + mu2 c' is constant on it.  No XOR is involved.
 *
 * Usage: ./special_lines p        (p = 47 takes a few minutes on 2 cores)
 */
#include <stdio.h>
#include <stdlib.h>

typedef long long ll;
static ll P, M, K1, K3;

static inline ll md(ll x) { x %= P; return x < 0 ? x + P : x; }
static inline ll ah(ll x) { return x >= M ? x - M : M - x; }
static inline void fold(ll x, ll y, ll *f1, ll *f2) {
    ll hx = ah(x), hy = ah(y);
    *f1 = md(hx * hx - hy * hy + x);
    *f2 = md(2 * hx * hy + y);
}
/* a' and c' of the cross-mix after four Feistel steps */
static inline void ac(const ll *x, ll *a2, ll *c2) {
    ll a = x[0], b = x[1], c = x[2], d = x[3], f1, f2;
    for (int i = 0; i < 4; i++) {
        fold(c, d, &f1, &f2);
        ll na = c, nb = d, nc = md(a + f1), nd = md(b + f2);
        a = na; b = nb; c = nc; d = nd;
    }
    fold(b, d, &f1, &f2);
    *a2 = md(a + K1 * c + f1);
    *c2 = md(c + K3 * *a2 + f2);
}
/* 1 if L1 holds on the line x0 + t u (the points (a', c') are not collinear) */
static int l1_ok(const ll *x0, const ll *u) {
    ll A0 = 0, C0 = 0, dA = 0, dC = 0; int have = 0;
    for (ll t = 0; t < P; t++) {
        ll x[4], a2, c2;
        for (int i = 0; i < 4; i++) x[i] = md(x0[i] + t * u[i]);
        ac(x, &a2, &c2);
        if (t == 0) { A0 = a2; C0 = c2; continue; }
        ll ea = md(a2 - A0), ec = md(c2 - C0);
        if (!have) { if (ea || ec) { dA = ea; dC = ec; have = 1; } }
        else if (md(ea * dC - ec * dA)) return 1;
    }
    return 0;
}
/* z^e in F_p[i] */
static void fpow(ll x, ll y, int e, ll *rx, ll *ry) {
    ll ax = 1, ay = 0;
    while (e) {
        if (e & 1) { ll tx = md(ax * x - ay * y), ty = md(ax * y + ay * x); ax = tx; ay = ty; }
        ll sx = md(x * x - y * y), sy = md(2 * x * y); x = sx; y = sy;
        e >>= 1;
    }
    *rx = ax; *ry = ay;
}
/* the slopes (x : y) with Im((x + iy)^e) = 0, normalized to (1, l) or (0, 1) */
static int slopes(int e, ll (*out)[2]) {
    int n = 0; ll rx, ry;
    for (ll l = 0; l < P; l++) { fpow(1, l, e, &rx, &ry); if (ry == 0) { out[n][0] = 1; out[n][1] = l; n++; } }
    fpow(0, 1, e, &rx, &ry); if (ry == 0) { out[n][0] = 0; out[n][1] = 1; n++; }
    return n;
}

int main(int argc, char **argv) {
    P = argc > 1 ? atoll(argv[1]) : 47; M = P / 2;
    K1 = 196883 % P; K3 = 143 % P;
    ll S16[64][2], S8[64][2];
    int n16 = slopes(16, S16), n8 = slopes(8, S8);
    printf("p=%lld  slopes with zeta^16 in F_p: %d   with eta^8 in F_p: %d\n", P, n16, n8);

    /* A: (c, d)-direction special, (a, b)-direction any; offsets with the pivot coordinate 0 */
    ll failA = 0, linesA = 0;
    for (int s = 0; s < n16; s++) {
        int piv = S16[s][0] ? 2 : 3;
        #pragma omp parallel for schedule(dynamic, 1) reduction(+ : failA, linesA)
        for (ll ab = 0; ab < P * P; ab++) {
            ll u[4] = {ab / P, ab % P, S16[s][0], S16[s][1]};
            for (ll o = 0; o < P * P * P; o++) {
                ll x0[4], r = o;
                for (int i = 3; i >= 0; i--) { if (i == piv) { x0[i] = 0; continue; } x0[i] = r % P; r /= P; }
                linesA++;
                if (!l1_ok(x0, u)) {
                    failA++;
                    #pragma omp critical
                    printf("  A fails: x0=(%lld,%lld,%lld,%lld) u=(%lld,%lld,%lld,%lld)\n",
                           x0[0], x0[1], x0[2], x0[3], u[0], u[1], u[2], u[3]);
                }
            }
        }
    }
    /* B: (c, d) fixed, (a, b)-direction special */
    ll failB = 0, linesB = 0;
    for (int s = 0; s < n8; s++) {
        int piv = S8[s][0] ? 0 : 1;
        ll u[4] = {S8[s][0], S8[s][1], 0, 0};
        #pragma omp parallel for schedule(dynamic, 64) reduction(+ : failB, linesB)
        for (ll o = 0; o < P * P * P; o++) {
            ll x0[4], r = o;
            for (int i = 3; i >= 0; i--) { if (i == piv) { x0[i] = 0; continue; } x0[i] = r % P; r /= P; }
            linesB++;
            if (!l1_ok(x0, u)) {
                failB++;
                #pragma omp critical
                printf("  B fails: x0=(%lld,%lld,%lld,%lld) u=(%lld,%lld,0,0)\n",
                       x0[0], x0[1], x0[2], x0[3], u[0], u[1]);
            }
        }
    }
    printf("A: %lld special lines, %lld L1 failures\nB: %lld special lines, %lld L1 failures\n",
           linesA, failA, linesB, failB);
    return 0;
}
