"""Degree bookkeeping behind the hyperplane proof, checked with exact polynomials.

Four inverse Feistel steps along a horizontal line y(s) = (a0 + s da, b0, c0 + s dc, d0) give
x = F^-4(y(s)) = (h0, h1).  With each fold's sign fixed (sigma in {+1, -1}^4) every coordinate is
a polynomial in s.  The proof needs, for each case, the four degrees of
(Re h0, Im h0, Re h1, Im h1) = (x.a, x.b, x.c, x.d) to be distinct and at least 1: then no
nonzero functional is constant along the line, for any sign pattern.

This script computes the polynomials over F_p for p = 2^127 - 1 at random parameters in each
case of the proof, for all 16 sign patterns, and prints the degrees it finds.
"""
import itertools
import random

P = (1 << 127) - 1
M = P // 2


def trim(a):
    a = [x % P for x in a]
    while a and a[-1] == 0:
        a.pop()
    return a


def add(a, b):
    n = max(len(a), len(b))
    return trim([(a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0) for i in range(n)])


def neg(a):
    return trim([-x for x in a])


def sub(a, b):
    return add(a, neg(b))


def mul(a, b):
    if not a or not b:
        return []
    r = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            r[i + j] += x * y
    return trim(r)


def const(c):
    return trim([c])


def deg(a):
    return len(a) - 1   # -1 for the zero polynomial


def back(h_next, h, sig):
    """h_prev = h_next - K(h) with the fold's sign fixed: K(h) = h + (X^2 - Y^2, 2 sig X Y)."""
    X, Y = sub(h[0], const(M)), sub(h[1], const(M))
    g1 = sub(mul(X, X), mul(Y, Y))
    g2 = mul(const(2 * sig), mul(X, Y))
    return (sub(sub(h_next[0], h[0]), g1), sub(sub(h_next[1], h[1]), g2))


def degrees(a0, b0, c0, d0, da, dc, sigs):
    h4 = (trim([a0, da]), const(b0))
    h5 = (trim([c0, dc]), const(d0))
    h3 = back(h5, h4, sigs[0])
    h2 = back(h4, h3, sigs[1])
    h1 = back(h3, h2, sigs[2])
    h0 = back(h2, h1, sigs[3])
    return tuple(deg(q) for q in (h0[0], h0[1], h1[0], h1[1]))


def fold2(x, y):
    hx = x - M if x >= M else M - x
    hy = y - M if y >= M else M - y
    return (2 * hx * hy + y) % P


def run():
    rnd = random.Random(2026)
    r = lambda: rnd.randrange(P)
    cases = {}
    # (1) da != 0, b0 != m
    cases['da!=0, b0!=m'] = lambda: (r(), r(), r(), r(), r() or 1, r())
    # (1') da != 0, b0 = m, d0 != -1
    cases['da!=0, b0=m, d0!=-1'] = lambda: (r(), M, r(), r(), r() or 1, r())
    # (1'') da != 0, b0 = m, d0 = -1
    cases['da!=0, b0=m, d0=-1'] = lambda: (r(), M, r(), P - 1, r() or 1, r())
    # (2) da = 0, b0 != -1, I3 != 0 (generic)
    cases['da=0, b0!=-1, I3!=0'] = lambda: (r(), r(), r(), r(), 0, r() or 1)

    # (2') da = 0, b0 != -1, I3 = 0: choose d0 = m + F2(a0, b0)
    def c2p():
        a0, b0 = r(), r()
        return (a0, b0, r(), (M + fold2(a0, b0)) % P, 0, r() or 1)
    cases['da=0, b0!=-1, I3=0'] = c2p

    # the exceptional family: da = 0, b0 = -1, I3 = 0
    def exc():
        a0 = r()
        return (a0, P - 1, r(), (M + fold2(a0, P - 1)) % P, 0, r() or 1)
    cases['EXCEPTION da=0, b0=-1, I3=0'] = exc

    for name, gen in cases.items():
        seen = set()
        for _ in range(4):
            args = gen()
            for sigs in itertools.product((1, -1), repeat=4):
                seen.add(degrees(*args, sigs))
        print(f'{name:32s} degrees (x.a, x.b, x.c, x.d): {sorted(seen)}')


if __name__ == '__main__':
    run()
