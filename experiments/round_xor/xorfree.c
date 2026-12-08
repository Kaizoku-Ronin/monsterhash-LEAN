/*
 * The XOR-free claims behind the whole-round reduction (see README.md), checked exhaustively.
 *
 * Model: MonsterHash v1.0's round at a Mersenne modulus p = 2^W - 1, constants mod p, as in
 * experiments/invariants/model.py.  T = XM o F^4 is the round without its linear SL(2) step and
 * rotation.  y = F^4(x); the cross-mix gives
 *     a' = y.a + K1 y.c + F1(y.b, y.d)          (no XOR)
 *     c' = y.c + K3 a'  + F2(y.b, y.d)          (no XOR)
 *     b' = XR(y.b, K2 y.d),  d' = XR(y.d, K4 b')
 * On H1 = {b' = 0} and H2 = {d' = K4 b'} the inverse cross-mix needs no XOR:
 *     H1: (y.b, y.d) = (K2 d', d'),   H2: (y.b, y.d) = (b', 0).
 * Psi1, Psi2 = F^-4 o (inverse cross-mix on H1, H2).
 *
 * Claims (all XOR-free):
 *   L1   no line V and (mu1, mu2) != 0 with mu1 a' + mu2 c' constant on V
 *   L2j  no line l in H_j with Psi_j(l) inside a hyperplane            (j = 1, 2)
 *   L3a  y.d is not constant on any line   (implies: on any plane)
 *   L3b  y.b - K2 y.d is not constant on any line
 * Direct checks with the real XOR:
 *   hyp  no hyperplane V with T(V) inside a hyperplane
 *   lin  no line V with T(V) inside a line
 *
 * Usage: ./xorfree W check      check in {self, l1l3, l2, hyp, lin}
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>

typedef long long ll;
static int W;
static ll P, M, K1, K2, K3, K4;
static ll *INV;

static inline ll md(ll x) { x %= P; return x < 0 ? x + P : x; }
static inline ll ah(ll x) { return x >= M ? x - M : M - x; }
static inline void fold(ll x, ll y, ll *f1, ll *f2) {
    ll hx = ah(x), hy = ah(y);
    *f1 = md(hx * hx - hy * hy + x);
    *f2 = md(2 * hx * hy + y);
}
static inline ll xr(ll b, ll X) { ll t = b ^ X; return t == P ? b : t; }

static inline void f4(const ll *x, ll *y) {
    ll a = x[0], b = x[1], c = x[2], d = x[3], f1, f2;
    for (int i = 0; i < 4; i++) {
        fold(c, d, &f1, &f2);
        ll na = c, nb = d, nc = md(a + f1), nd = md(b + f2);
        a = na; b = nb; c = nc; d = nd;
    }
    y[0] = a; y[1] = b; y[2] = c; y[3] = d;
}
static inline void f4inv(const ll *y, ll *x) {
    ll a = y[0], b = y[1], c = y[2], d = y[3], f1, f2;
    for (int i = 0; i < 4; i++) {          /* (L', R') -> (R' - K(L'), L') */
        fold(a, b, &f1, &f2);
        ll na = md(c - f1), nb = md(d - f2), nc = a, nd = b;
        a = na; b = nb; c = nc; d = nd;
    }
    x[0] = a; x[1] = b; x[2] = c; x[3] = d;
}
static inline void xm(const ll *y, ll *z) {
    ll f1, f2;
    fold(y[1], y[3], &f1, &f2);
    ll a2 = md(y[0] + K1 * y[2] + f1);
    ll b2 = xr(y[1], md(K2 * y[3]));
    ll c2 = md(y[2] + K3 * a2 + f2);
    ll d2 = xr(y[3], md(K4 * b2));
    z[0] = a2; z[1] = b2; z[2] = c2; z[3] = d2;
}
static inline void xminv(const ll *z, ll *y) {
    ll d = xr(z[3], md(K4 * z[1]));
    ll b = xr(z[1], md(K2 * d));
    ll f1, f2;
    fold(b, d, &f1, &f2);
    ll c = md(z[2] - K3 * z[0] - f2);
    ll a = md(z[0] - K1 * c - f1);
    y[0] = a; y[1] = b; y[2] = c; y[3] = d;
}
static inline void T(const ll *x, ll *z) { ll y[4]; f4(x, y); xm(y, z); }
static inline void Tinv(const ll *z, ll *x) { ll y[4]; xminv(z, y); f4inv(y, x); }

/* the inverse cross-mix on the slices, with (y.b, y.d) given: no XOR */
static inline void slice_inv(ll a2, ll c2, ll yb, ll yd, ll *y) {
    ll f1, f2;
    fold(yb, yd, &f1, &f2);
    ll c = md(c2 - K3 * a2 - f2);
    ll a = md(a2 - K1 * c - f1);
    y[0] = a; y[1] = yb; y[2] = c; y[3] = yd;
}
/* H1 = {b' = 0}: coordinates (a', c', d') */
static inline void psi1(const ll *w, ll *x) {
    ll y[4]; slice_inv(w[0], w[1], md(K2 * w[2]), w[2], y); f4inv(y, x);
}
/* H2 = {d' = K4 b'}: coordinates (a', b', c') */
static inline void psi2(const ll *w, ll *x) {
    ll y[4]; slice_inv(w[0], w[2], w[1], 0, y); f4inv(y, x);
}

/* ---- incremental rank in F_p^4 */
typedef struct { ll row[4][4]; int piv[4]; int r; } Basis;
static inline int add_vec(Basis *B, const ll *v0) {
    ll v[4] = {v0[0], v0[1], v0[2], v0[3]};
    for (int i = 0; i < B->r; i++) {
        int pc = B->piv[i];
        if (v[pc]) {
            ll f = v[pc];
            for (int k = 0; k < 4; k++) v[k] = md(v[k] - f * B->row[i][k]);
        }
    }
    int pc = -1;
    for (int k = 0; k < 4; k++) if (v[k]) { pc = k; break; }
    if (pc < 0) return 0;
    ll iv = INV[v[pc]];
    for (int k = 0; k < 4; k++) v[k] = md(v[k] * iv);
    for (int i = 0; i < B->r; i++) {           /* keep rows reduced at the new pivot */
        ll f = B->row[i][pc];
        if (f) for (int k = 0; k < 4; k++) B->row[i][k] = md(B->row[i][k] - f * v[k]);
    }
    memcpy(B->row[B->r], v, sizeof v);
    B->piv[B->r] = pc;
    B->r++;
    return 1;
}

/* normalized direction number idx in F_p^k (first nonzero coordinate 1); returns pivot */
static ll ndirs(int k) { ll n = 0, q = 1; for (int i = 0; i < k; i++) { n += q; q *= P; } return n; }
static int dir_of(int k, ll idx, ll *u) {
    ll q = 1; for (int i = 0; i < k - 1; i++) q *= P;    /* p^(k-1) tails at pivot 0 */
    for (int j = 0; j < k; j++) {
        if (idx < q) {
            for (int i = 0; i < k; i++) u[i] = 0;
            u[j] = 1;
            for (int i = k - 1; i > j; i--) { u[i] = idx % P; idx /= P; }
            return j;
        }
        idx -= q; q /= P;
    }
    return -1;
}
/* the point of the coset number idx with coordinate j = 0 */
static void base_of(int k, int j, ll idx, ll *x) {
    for (int i = k - 1; i >= 0; i--) {
        if (i == j) { x[i] = 0; continue; }
        x[i] = idx % P; idx /= P;
    }
}

static void setup(int w) {
    W = w; P = (1LL << W) - 1; M = P / 2;
    K1 = 196883 % P; K2 = 744 % P; K3 = 143 % P; K4 = 168 % P;
    INV = malloc(sizeof(ll) * P);
    INV[0] = 0;
    for (ll a = 1; a < P; a++) {               /* a^(p-2) */
        ll r = 1, b = a, e = P - 2;
        while (e) { if (e & 1) r = r * b % P; b = b * b % P; e >>= 1; }
        INV[a] = r;
    }
}

static int self_test(void) {
    srand(12345);
    int bad = 0;
    for (int it = 0; it < 200000; it++) {
        ll x[4], z[4], x2[4], w[3], v[4];
        for (int i = 0; i < 4; i++) x[i] = rand() % P;
        T(x, z); Tinv(z, x2);
        if (memcmp(x, x2, sizeof x)) bad++;
        /* slice H2: points with y.d = 0 */
        ll y[4]; f4(x, y); y[3] = 0; f4inv(y, x2); T(x2, z);
        if (z[3] != md(K4 * z[1])) bad++;
        w[0] = z[0]; w[1] = z[1]; w[2] = z[2]; psi2(w, v);
        if (memcmp(v, x2, sizeof v)) bad++;
        /* slice H1: points with y.b = K2 y.d */
        f4(x, y); y[1] = md(K2 * y[3]); f4inv(y, x2); T(x2, z);
        if (z[1] != 0) bad++;
        w[0] = z[0]; w[1] = z[2]; w[2] = z[3]; psi1(w, v);
        if (memcmp(v, x2, sizeof v)) bad++;
    }
    printf("self-test p=%lld: %s (K1..K4 = %lld %lld %lld %lld)\n", P, bad ? "FAIL" : "ok", K1, K2, K3, K4);
    return bad;
}

/* L1, L3a, L3b over every line of F_p^4 */
static void check_l1l3(void) {
    ll nd = ndirs(4), ncos = P * P * P;
    ll f_l1 = 0, f_l3a = 0, f_l3b = 0, printed = 0;
    #pragma omp parallel for schedule(dynamic, 16) reduction(+ : f_l1, f_l3a, f_l3b)
    for (ll di = 0; di < nd; di++) {
        ll u[4]; int j = dir_of(4, di, u);
        for (ll ci = 0; ci < ncos; ci++) {
            ll x0[4]; base_of(4, j, ci, x0);
            int ok1 = 0, ok3a = 0, ok3b = 0;
            ll A0 = 0, C0 = 0, dA = 0, dC = 0, D0 = 0, B0 = 0; int haveDir = 0;
            for (ll t = 0; t < P && !(ok1 && ok3a && ok3b); t++) {
                ll x[4], y[4], f1, f2;
                for (int i = 0; i < 4; i++) x[i] = md(x0[i] + t * u[i]);
                f4(x, y);
                fold(y[1], y[3], &f1, &f2);
                ll a2 = md(y[0] + K1 * y[2] + f1), c2 = md(y[2] + K3 * a2 + f2);
                ll e3 = md(y[1] - K2 * y[3]);
                if (t == 0) { A0 = a2; C0 = c2; D0 = y[3]; B0 = e3; continue; }
                if (y[3] != D0) ok3a = 1;
                if (e3 != B0) ok3b = 1;
                if (!ok1) {
                    ll ea = md(a2 - A0), ec = md(c2 - C0);
                    if (!haveDir) { if (ea || ec) { dA = ea; dC = ec; haveDir = 1; } }
                    else if (md(ea * dC - ec * dA)) ok1 = 1;
                }
            }
            if (!ok1) { f_l1++;
                #pragma omp critical
                { if (printed++ < 12) printf("  L1 fails: x0=(%lld,%lld,%lld,%lld) u=(%lld,%lld,%lld,%lld) dir(a',c')=(%lld,%lld)%s\n",
                    x0[0], x0[1], x0[2], x0[3], u[0], u[1], u[2], u[3], dA, dC, haveDir ? "" : " [both constant]"); } }
            if (!ok3a) { f_l3a++;
                #pragma omp critical
                { if (printed++ < 24) printf("  L3a fails: x0=(%lld,%lld,%lld,%lld) u=(%lld,%lld,%lld,%lld) y.d=%lld\n",
                    x0[0], x0[1], x0[2], x0[3], u[0], u[1], u[2], u[3], D0); } }
            if (!ok3b) { f_l3b++;
                #pragma omp critical
                { if (printed++ < 36) printf("  L3b fails: x0=(%lld,%lld,%lld,%lld) u=(%lld,%lld,%lld,%lld) y.b-K2y.d=%lld\n",
                    x0[0], x0[1], x0[2], x0[3], u[0], u[1], u[2], u[3], B0); } }
        }
    }
    printf("p=%lld lines=%lld  L1 failures=%lld  L3a failures=%lld  L3b failures=%lld\n",
           P, nd * ncos, f_l1, f_l3a, f_l3b);
}

/* L2: lines in H_j (3 coordinates); counts them by the dimension of Psi_j(l)'s affine span */
static void check_l2(int jj) {
    ll nd = ndirs(3), ncos = P * P, printed = 0, maxpts = 0;
    ll c0 = 0, c1 = 0, c2 = 0, c3 = 0;
    #pragma omp parallel for schedule(dynamic, 16) reduction(+ : c0, c1, c2, c3) reduction(max : maxpts)
    for (ll di = 0; di < nd; di++) {
        ll u[3]; int j = dir_of(3, di, u);
        for (ll ci = 0; ci < ncos; ci++) {
            ll w0[3]; base_of(3, j, ci, w0);
            Basis B; B.r = 0;
            ll X0[4]; ll t;
            for (t = 0; t < P && B.r < 4; t++) {
                ll w[3], x[4];
                for (int i = 0; i < 3; i++) w[i] = md(w0[i] + t * u[i]);
                if (jj == 1) psi1(w, x); else psi2(w, x);
                if (t == 0) { memcpy(X0, x, sizeof x); continue; }
                ll dv[4]; for (int i = 0; i < 4; i++) dv[i] = md(x[i] - X0[i]);
                add_vec(&B, dv);
            }
            if (t > maxpts) maxpts = t;
            if (B.r == 0) c0++; else if (B.r == 1) c1++; else if (B.r == 2) c2++; else if (B.r == 3) c3++;
            if (B.r < 4) {
                /* the normal of the hyperplane: kernel of the basis rows (rank 3 case) */
                ll y[4]; slice_inv(0, 0, 0, 0, y);
                #pragma omp critical
                { if (printed++ < 40) {
                    ll w[3] = {w0[0], w0[1], w0[2]}, yy[4];
                    if (jj == 1) slice_inv(w[0], w[1], md(K2 * w[2]), w[2], yy);
                    else slice_inv(w[0], w[2], w[1], 0, yy);
                    ll w1[3] = {md(w0[0] + u[0]), md(w0[1] + u[1]), md(w0[2] + u[2])}, y1[4];
                    if (jj == 1) slice_inv(w1[0], w1[1], md(K2 * w1[2]), w1[2], y1);
                    else slice_inv(w1[0], w1[2], w1[1], 0, y1);
                    printf("  L2(H%d) span dim %d: w0=(%lld,%lld,%lld) u=(%lld,%lld,%lld)  y0=(%lld,%lld,%lld,%lld) dy=(%lld,%lld,%lld,%lld)  rows:",
                        jj, B.r, w0[0], w0[1], w0[2], u[0], u[1], u[2], yy[0], yy[1], yy[2], yy[3],
                        md(y1[0] - yy[0]), md(y1[1] - yy[1]), md(y1[2] - yy[2]), md(y1[3] - yy[3]));
                    for (int r = 0; r < B.r; r++) printf(" (%lld,%lld,%lld,%lld)", B.row[r][0], B.row[r][1], B.row[r][2], B.row[r][3]);
                    printf("\n"); } }
            }
        }
    }
    printf("p=%lld H%d lines=%lld  span dim 0/1/2/3: %lld %lld %lld %lld  (most points needed: %lld)\n",
           P, jj, nd * ncos, c0, c1, c2, c3, maxpts);
}

/* Direct: hyperplanes V = {nu . x = kappa} with T(V) inside a hyperplane (real XOR) */
static void check_hyp(void) {
    ll nd = ndirs(4), fails = 0, printed = 0, maxpts = 0;
    #pragma omp parallel for schedule(dynamic, 64) reduction(+ : fails) reduction(max : maxpts)
    for (ll di = 0; di < nd; di++) {
        ll nu[4]; int j = dir_of(4, di, nu);
        int fr[3], q = 0; for (int i = 0; i < 4; i++) if (i != j) fr[q++] = i;
        for (ll kap = 0; kap < P; kap++) {
            Basis B; B.r = 0; ll Z0[4]; ll n = 0, tot = P * P * P;
            for (ll idx = 0; idx < tot && B.r < 4; idx++, n++) {
                ll x[4], z[4];
                ll r = idx; x[fr[0]] = r % P; r /= P; x[fr[1]] = r % P; r /= P; x[fr[2]] = r % P;
                ll s = kap; for (int i = 0; i < 3; i++) s -= nu[fr[i]] * x[fr[i]];
                x[j] = md(s);
                T(x, z);
                if (idx == 0) { memcpy(Z0, z, sizeof z); continue; }
                ll dv[4]; for (int i = 0; i < 4; i++) dv[i] = md(z[i] - Z0[i]);
                add_vec(&B, dv);
            }
            if (n > maxpts) maxpts = n;
            if (B.r < 4) { fails++;
                #pragma omp critical
                { if (printed++ < 12) printf("  hyperplane survives: nu=(%lld,%lld,%lld,%lld) kappa=%lld\n",
                    nu[0], nu[1], nu[2], nu[3], kap); } }
        }
    }
    printf("p=%lld hyperplanes=%lld  surviving T=%lld  (most points needed: %lld)\n", P, nd * P, fails, maxpts);
}

/* Direct: lines V with T(V) inside a line (real XOR) */
static void check_lin(void) {
    ll nd = ndirs(4), ncos = P * P * P, fails = 0;
    #pragma omp parallel for schedule(dynamic, 16) reduction(+ : fails)
    for (ll di = 0; di < nd; di++) {
        ll u[4]; int j = dir_of(4, di, u);
        for (ll ci = 0; ci < ncos; ci++) {
            ll x0[4]; base_of(4, j, ci, x0);
            Basis B; B.r = 0; ll Z0[4];
            for (ll t = 0; t < P && B.r < 2; t++) {
                ll x[4], z[4];
                for (int i = 0; i < 4; i++) x[i] = md(x0[i] + t * u[i]);
                T(x, z);
                if (t == 0) { memcpy(Z0, z, sizeof z); continue; }
                ll dv[4]; for (int i = 0; i < 4; i++) dv[i] = md(z[i] - Z0[i]);
                add_vec(&B, dv);
            }
            if (B.r < 2) fails++;
        }
    }
    printf("p=%lld lines=%lld  surviving T=%lld\n", P, nd * ncos, fails);
}

int main(int argc, char **argv) {
    if (argc < 3) { fprintf(stderr, "usage: %s W check\n", argv[0]); return 1; }
    setup(atoi(argv[1]));
    if (self_test()) return 2;
    if (!strcmp(argv[2], "l1l3")) check_l1l3();
    else if (!strcmp(argv[2], "l2")) { check_l2(1); check_l2(2); }
    else if (!strcmp(argv[2], "hyp")) check_hyp();
    else if (!strcmp(argv[2], "lin")) check_lin();
    return 0;
}
