"""E1b: formal degrees of v1.0's round, for all 16 rounds, checked against measurement.

Degrees propagate through the model's round by the usual rules (a sum takes the larger
degree, a product adds degrees), assuming no leading coefficients cancel.  The SL(2) step
uses each round key's zero pattern.  This gives an upper bound for every round.  We check
that it is exact by measuring true degrees with FLINT: at p = 2^127 - 1 for r <= 4, and at
p = 2^61 - 1 (word-size coefficients) for r = 5.  Degrees do not depend on p once p exceeds
them, unless a coefficient happens to vanish mod p.

Usage: python3 e1_formal.py [measure5]
"""

import random
import sys
import time

import model
from model import ref


def formal(rounds, cap_const=True):
    """Formal degrees of (a, b, c, d) after each round, input along a line in the rate."""
    d = [1, 1, 0 if cap_const else 1, 0 if cap_const else 1]
    out = []
    for i in range(rounds):
        A = [x if x < ref.P // 2 else x - ref.P for x in ref.KEYS[i][0]]
        a, b, c, e = d

        def lin(u, v, cu, cv):
            return max(u if cu else -1, v if cv else -1, 0)

        a, b, c, e = (lin(a, b, A[0], A[2]), lin(a, b, A[1], A[3]),
                      lin(c, e, A[0], A[2]), lin(c, e, A[1], A[3]))

        def fold(x, y):
            return max(2 * x, 2 * y, x), max(x + y, y)

        for _ in range(4):
            f1, f2 = fold(c, e)
            a, b, c, e = c, e, max(a, f1), max(b, f2)
        f1, f2 = fold(b, e)
        a2 = max(a, c, f1)
        b2 = max(b, e)
        c2 = max(c, a2, f2)
        d2 = max(e, b2)
        d = [a2, b2, c2, d2]
        out.append(list(d))
    return out


def measure(rounds, p, seed=1):
    """True degrees along a random line in the rate, capacity = v1.0's IV mod p."""
    rng = random.Random(seed)
    if p.bit_length() <= 63:
        from flint import nmod_poly
        mk = lambda coeffs: nmod_poly(coeffs, p)  # noqa: E731
    else:
        from flint import fmpz_mod_poly_ctx
        ctx = fmpz_mod_poly_ctx(p)
        mk = lambda coeffs: ctx(coeffs)  # noqa: E731
    t = mk([0, 1])
    a0, b0, lam = (rng.randrange(1, p) for _ in range(3))
    s = (t + a0, t * lam + b0, mk([ref.IV[2] % p]), mk([ref.IV[3] % p]))
    signs = iter([rng.choice((1, -1)) for _ in range(5 * ref.R)])
    res = []
    for i in range(rounds):
        t0 = time.time()
        s = model.round_model(s, i, signs, p)
        res.append(([w.degree() for w in s], time.time() - t0))
    return res


if __name__ == "__main__":
    F = formal(ref.R)
    print("formal degrees (a, b, c, d) after each round; log2 of a*b; growth of a")
    prev = 1
    for r, d in enumerate(F, 1):
        import math
        print(f"r={r:2d}: a={d[0]}, b={d[1]}  log2(a)={math.log2(d[0]):6.2f}  "
              f"log2(a*b)={math.log2(d[0] * d[1]):7.2f}  growth={d[0] / prev:.2f}")
        prev = d[0]
    print()
    print("measured at p = 2^127 - 1 (seeds 1 and 2):")
    for seed in (1, 2):
        for r, (degs, dt) in enumerate(measure(4, ref.P, seed), 1):
            print(f"  seed {seed} r={r}: {degs}  formal {F[r - 1]}  "
                  f"{'match' if degs == F[r - 1] else 'MISMATCH'} ({dt:.1f}s)", flush=True)
    if "measure5" in sys.argv:
        p61 = (1 << 61) - 1
        print("measured at p = 2^61 - 1:")
        for r, (degs, dt) in enumerate(measure(5, p61, 3), 1):
            print(f"  r={r}: {degs}  formal {F[r - 1]}  "
                  f"{'match' if degs == F[r - 1] else 'MISMATCH'} ({dt:.1f}s)", flush=True)
