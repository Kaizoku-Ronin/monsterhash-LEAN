"""Forward analysis along lines: four Feistel steps, then the cross-mix's a' and c'.

With each fold's sign fixed, every coordinate is a polynomial in the line parameter t.
For a line x0 + t*u and a sign pattern (s1..s5), we compute
    a'(t)  and  g(t) = c'(t) - 143 a'(t) = c + F2(b, d)
and ask whether some nonzero (nu, mu) makes nu*a' + mu*g constant (rank of the
coefficient matrix of t^1..t^D below 2).
"""
import random

P127 = 2**127 - 1


class Field:
    def __init__(self, p):
        self.p = p
        self.m = p // 2  # mid p

    # ---- polynomials in t: lists, index = power -------------------------------
    def norm(self, a):
        a = [x % self.p for x in a]
        while a and a[-1] == 0:
            a.pop()
        return a

    def add(self, a, b):
        n = max(len(a), len(b))
        return self.norm([(a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0) for i in range(n)])

    def sub(self, a, b):
        return self.add(a, [-x for x in b])

    def mul(self, a, b):
        if not a or not b:
            return []
        r = [0] * (len(a) + len(b) - 1)
        for i, x in enumerate(a):
            if x:
                for j, y in enumerate(b):
                    r[i + j] += x * y
        return self.norm(r)

    def sc(self, k, a):
        return self.norm([k * x for x in a])

    def const(self, k):
        return self.norm([k])

    def ev(self, a, t):
        r = 0
        for x in reversed(a):
            r = (r * t + x) % self.p
        return r

    # ---- the round's pieces ----------------------------------------------------
    def sgn(self, x):
        return 1 if x % self.p >= self.m else -1

    def fold_poly(self, x, y, s):
        X = self.sub(x, self.const(self.m))
        Y = self.sub(y, self.const(self.m))
        f1 = self.add(self.sub(self.mul(X, X), self.mul(Y, Y)), x)
        f2 = self.add(self.sc(2 * s, self.mul(X, Y)), y)
        return f1, f2

    def feistel_poly(self, st, s):
        a, b, c, d = st
        f1, f2 = self.fold_poly(c, d, s)
        return (c, d, self.add(a, f1), self.add(b, f2))

    def ag_poly(self, st, s5):
        """a' and g = c' - 143 a' for a state of polynomials."""
        a, b, c, d = st
        f1, f2 = self.fold_poly(b, d, s5)
        ap = self.add(self.add(a, self.sc(196883, c)), f1)
        g = self.add(c, f2)
        return ap, g

    def fold_val(self, x, y):
        p, m = self.p, self.m
        X, Y = (x - m) % p, (y - m) % p
        s = self.sgn(x) * self.sgn(y)
        return ((X * X - Y * Y + x) % p, (2 * s * X * Y + y) % p), s

    def forward_val(self, st):
        """Actual values and the signs met: four Feistel steps, then a' and g."""
        p = self.p
        a, b, c, d = st
        signs = []
        for _ in range(4):
            (f1, f2), s = self.fold_val(c, d)
            signs.append(s)
            a, b, c, d = c, d, (a + f1) % p, (b + f2) % p
        (f1, f2), s = self.fold_val(b, d)
        signs.append(s)
        ap = (a + 196883 * c + f1) % p
        g = (c + f2) % p
        return ap, g, tuple(signs)

    def line_polys(self, x0, u, signs):
        st = tuple(self.norm([x0[i], u[i]]) for i in range(4))
        for k in range(4):
            st = self.feistel_poly(st, signs[k])
        return self.ag_poly(st, signs[4]), st

    # ---- rank of [a'_1..a'_D ; g_1..g_D] ---------------------------------------
    def rank2(self, ap, g):
        D = max(len(ap), len(g))
        r1 = [(ap[i] if i < len(ap) else 0) for i in range(1, D)]
        r2 = [(g[i] if i < len(g) else 0) for i in range(1, D)]
        nz1 = any(r1)
        nz2 = any(r2)
        if not nz1 and not nz2:
            return 0
        if not nz1 or not nz2:
            return 1
        # find a pivot in r1
        j = next(i for i, x in enumerate(r1) if x)
        inv = pow(r1[j], -1, self.p)
        k = r2[j] * inv % self.p
        return 2 if any((r2[i] - k * r1[i]) % self.p for i in range(len(r1))) else 1


def deg(a):
    return len(a) - 1


# ---- F_{p^2} = F_p[i], i^2 = -1 ------------------------------------------------
class C2:
    def __init__(self, p):
        self.p = p

    def mul(self, x, y):
        p = self.p
        return ((x[0] * y[0] - x[1] * y[1]) % p, (x[0] * y[1] + x[1] * y[0]) % p)

    def pw(self, x, n):
        r = (1, 0)
        while n:
            if n & 1:
                r = self.mul(r, x)
            x = self.mul(x, x)
            n >>= 1
        return r

    def conj(self, x):
        return (x[0], (-x[1]) % self.p)

    def inv(self, x):
        n = (x[0] * x[0] + x[1] * x[1]) % self.p
        ni = pow(n, -1, self.p)
        c = self.conj(x)
        return (c[0] * ni % self.p, c[1] * ni % self.p)


def unit_roots(p, order):
    """The elements w of norm 1 with w^order = 1 (order | p + 1)."""
    F = C2(p)
    assert (p + 1) % order == 0
    rnd = random.Random(1)
    while True:
        z = (rnd.randrange(1, p), rnd.randrange(1, p))
        w = F.mul(z, F.inv(F.conj(z)))  # z / conj z, norm 1
        g = F.pw(w, (p + 1) // order)
        if F.pw(g, order // 2) != (1, 0):
            break
    return [F.pw(g, k) for k in range(order)]


def direction_of(p, w):
    """A zeta with zeta / conj(zeta) = w."""
    if w == ((-1) % p, 0):
        return (0, 1)
    return ((1 + w[0]) % p, w[1] % p)
