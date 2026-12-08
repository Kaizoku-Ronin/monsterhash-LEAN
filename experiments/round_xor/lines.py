"""Lines run forward (Theorem K, lines): degrees at 2^127 - 1 for every sign pattern.

For a line x0 + t u and each of the 32 sign patterns, the cross-mix's a' and
g = c' - 143 a' are polynomials in t.  'rank 2' means no nonzero combination of them
is constant.  Prints, for random lines of each kind, the multiset of
(deg a', deg g, rank) over the patterns.  Run: python3 lines.py > lines.out
"""
import random, itertools
from lines_model import Field, C2, P127, unit_roots, direction_of, deg

p = P127
Fd = Field(p); F = C2(p); m = Fd.m
rnd = random.Random(2026)
pats = list(itertools.product([1, -1], repeat=5))

def profile(x0, u, only=None):
    cnt = {}
    for s in pats:
        if only and not only(s):
            continue
        (AP, G), _ = Fd.line_polys(x0, u, s)
        v = (deg(AP), deg(G), Fd.rank2(AP, G))
        cnt[v] = cnt.get(v, 0) + 1
    return dict(sorted(cnt.items()))

def rnd_line(u_cd=None, u_ab=None):
    x0 = [rnd.randrange(p) for _ in range(4)]
    ab = u_ab if u_ab else [rnd.randrange(p), rnd.randrange(p)]
    cd = u_cd if u_cd is not None else [rnd.randrange(p), rnd.randrange(p)]
    return x0, ab + cd

def order(w):
    for k in (1, 2, 4, 8, 16):
        if F.pw(w, k) == (1, 0):
            return k

print("p = 2^127 - 1; (deg a', deg g, rank): number of sign patterns, over 4 lines each\n")
agg = {}
for _ in range(4):
    for k, v in profile(*rnd_line()).items():
        agg[k] = agg.get(k, 0) + v
print("generic line (zeta^16 not real):", agg)
agg = {}
for _ in range(4):
    for k, v in profile(*rnd_line(u_cd=[0, 0])).items():
        agg[k] = agg.get(k, 0) + v
print("(c, d) fixed, eta^8 not real:   ", agg)

print("\nspecial slopes zeta, zeta / conj(zeta) = w with w^16 = 1, random offsets:")
for w in unit_roots(p, 16):
    z = direction_of(p, w)
    agg = {}
    for _ in range(4):
        for k, v in profile(*rnd_line(u_cd=list(z))).items():
            agg[k] = agg.get(k, 0) + v
    print("  order of w = %2d:" % order(w), agg)

print("\nspecial slopes eta with (c, d) fixed, w^8 = 1:")
for w in unit_roots(p, 8):
    z = direction_of(p, w)
    agg = {}
    for _ in range(4):
        x0, u = rnd_line(u_cd=[0, 0], u_ab=list(z))
        for k, v in profile(x0, u).items():
            agg[k] = agg.get(k, 0) + v
    print("  order of w = %2d:" % order(w), agg)

print("\nthe deepest horizontal family: d-direction 0, d = 0, b = m - s1 (c - m) along the line")
for s1 in (1, -1):
    agg = {}
    for _ in range(4):
        a0, ua, c0, uc = (rnd.randrange(p) for _ in range(4))
        x0 = [a0, (m - s1 * (c0 - m)) % p, c0, 0]
        u = [ua, (-s1 * uc) % p, uc, 0]
        for s in pats:
            if s[0] != s1:
                continue
            (AP, G), _ = Fd.line_polys(x0, u, s)
            lam = AP[16] * pow(G[16], -1, p) % p
            comb = Fd.sub(AP, Fd.sc(lam, G))
            k = (deg(AP), deg(G), "a' - %d g has degree %d" % (lam, deg(comb)), Fd.rank2(AP, G))
            agg[k] = agg.get(k, 0) + 1
    print("  s1 = %2d (patterns with that first sign):" % s1, dict(sorted(agg.items())))

def line_through(q0, k1, eta):
    """The line with (c, d) fixed at q0 + (m, m), direction eta, and R1 - (m, m) = k1 at t = 0."""
    c0, d0 = (q0[0] + m) % p, (q0[1] + m) % p
    s1 = Fd.sgn(c0) * Fd.sgn(d0)
    X, Y = q0
    f1 = (X * X - Y * Y + c0) % p
    f2 = (2 * s1 * X * Y + d0) % p
    return [(k1[0] + m - f1) % p, (k1[1] + m - f2) % p, c0, d0], [eta[0], eta[1], 0, 0]

print("\n(c, d) fixed, eta real, R1 - (m, m) real at t = 0 (R1's line through (-1, m)):")
for name, dval in (("random d", None), ("d = 0 (Y constant)", 0)):
    agg = {}
    for _ in range(4):
        dd = rnd.randrange(p) if dval is None else dval
        x0, u = line_through((rnd.randrange(p), (dd - m) % p), (rnd.randrange(p), 0),
                             (rnd.randrange(1, p), 0))
        for k, v in profile(x0, u).items():
            agg[k] = agg.get(k, 0) + v
    print("  %-19s" % (name + ":"), agg)
