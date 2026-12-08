"""E4: a real algebraic preimage attack on one round, at the toy prime p = 2^13 - 1.

Target function: one round of the model (true signs, XORs as additions) on the first block,
capacity = v1.0's initial value mod p, rate (x, y) unknown; output words a, b must hit a
target.  The attack enumerates the sign patterns it cannot know (4 of the 5 fold signs; the
first fold reads the capacity), solves each fixed-sign system with a resultant and root
finding over F_p, and keeps the candidates whose signs really match.  Brute force over all
p^2 rates gives the true answer.  The attack must find exactly the true preimages, and its
work should track (number of sign patterns) x D.
"""

import random
import time

import numpy as np
from flint import nmod_mpoly_ctx, nmod_poly

import model
from model import ref

p = (1 << 13) - 1
m = p // 2
rng = random.Random(11)
A, sh = ref.KEYS[0]
A = [v % p for v in A]
ra = pow(2, sh, p)
ivc, ivd = ref.IV[2] % p, ref.IV[3] % p


def sgn(v):
    return np.where(v >= m, 1, -1)


def fold_np(x, y):
    hx, hy = np.abs(x - m), np.abs(y - m)
    return (hx * hx - hy * hy + x) % p, (2 * hx * hy + y) % p


def true_round(x, y):
    """The model round with true signs, vectorised over arrays x, y (int64)."""
    a = (x * A[0] + y * A[2]) % p
    b = (x * A[1] + y * A[3]) % p
    c = np.full_like(x, (ivc * A[0] + ivd * A[2]) % p)
    d = np.full_like(x, (ivc * A[1] + ivd * A[3]) % p)
    sig = []
    for _ in range(4):
        sig.append(sgn(c) * sgn(d))
        fx, fy = fold_np(c, d)
        a, b, c, d = c, d, (a + fx) % p, (b + fy) % p
    sig.append(sgn(b) * sgn(d))
    fx, fy = fold_np(b, d)
    a2 = (a + c * 196883 + fx) % p
    b2 = (b + d * 744) % p
    return (a2 * ra) % p, b2, np.stack(sig)


# a target with at least one preimage
x0, y0 = rng.randrange(p), rng.randrange(p)
ta, tb, s0 = true_round(np.array([x0]), np.array([y0]))
ta, tb = int(ta[0]), int(tb[0])

t0 = time.time()
truth = []
ys = np.arange(p, dtype=np.int64)
for x_lo in range(0, p, 256):
    xs = np.arange(x_lo, min(p, x_lo + 256), dtype=np.int64)
    X = np.repeat(xs, p)
    Y = np.tile(ys, len(xs))
    oa, ob, _ = true_round(X, Y)
    for i in np.nonzero((oa == ta) & (ob == tb))[0]:
        truth.append((int(X[i]), int(Y[i])))
truth.sort()
first_sign = int(s0[0][0])
print(f"p = {p}: brute force over {p * p} rates found {len(truth)} preimage(s) "
      f"in {time.time() - t0:.1f}s; fold 1's sign is fixed: {first_sign:+d}")

ctx = nmod_mpoly_ctx.get(("x", "y"), modulus=p, ordering="lex")
gx, gy = ctx.gens()
found, work, t0 = set(), 0, time.time()
for pattern in range(16):
    signs = [first_sign] + [1 if (pattern >> j) & 1 else -1 for j in range(4)]
    s = (gx, gy, ctx.constant(ivc), ctx.constant(ivd))
    a, b, _, _ = model.round_model(s, 0, iter(signs), p, m)
    f, g = a - ta, b - tb
    r = f.resultant(g, "y")
    D = int(r.degrees()[0])
    work += D
    coeffs = [0] * (D + 1)
    for (e, _), cf in r.to_dict().items():
        coeffs[e] = int(cf)
    for xr in [int(z[0]) for z in nmod_poly(coeffs, p).roots()]:
        # the y values for this x: common roots of f(xr, y) and g(xr, y)
        fy = f.compose(ctx.constant(xr), gy)
        gy_ = g.compose(ctx.constant(xr), gy)
        h = fy.gcd(gy_)
        hd = int(h.degrees()[1]) if not h.is_constant() else 0
        hc = [0] * (hd + 1)
        for (_, e), cf in h.to_dict().items():
            hc[e] = int(cf)
        for yr in ([int(z[0]) for z in nmod_poly(hc, p).roots()] if hd > 0 else []):
            oa1, ob1, sg1 = true_round(np.array([xr]), np.array([yr]))
            if int(oa1[0]) == ta and int(ob1[0]) == tb and list(sg1[:, 0]) == signs:
                found.add((xr, yr))
print(f"algebraic attack: 16 sign patterns, total D = {work} candidate solutions handled, "
      f"{len(found)} preimage(s) found in {time.time() - t0:.1f}s")
print("matches brute force:", sorted(found) == truth)
