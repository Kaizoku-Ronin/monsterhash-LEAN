"""The algebraic model of MonsterHash v1.0's round used by the round-count experiments.

The model is the round an algebraic attacker would most like to face:

* every fold call has a fixed sign sigma = sign(x - m) * sign(y - m), so the fold is the
  polynomial map F(x, y) = ((x - m)^2 - (y - m)^2 + x, 2*sigma*(x - m)*(y - m) + y);
* the cross-mix's two bitwise XORs are replaced by additions of the same masks,
  b' = b + 744 d and d' = d + 168 b', which are linear.

With these two changes a round is a polynomial map over F_p.  Everything else (the SL(2)
step, the four Feistel steps, the cross-mix, the rotation as multiplication by 2^s) is
exactly v1.0's round, with v1.0's sixteen round keys.

`round_model` works on any ring elements that support +, -, * and multiplication by
Python integers: Python ints mod p, FLINT univariate or multivariate polynomials.
"""

import os
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "reference"))
import monsterhash_v10 as ref  # noqa: E402

P127 = ref.P


def fold(x, y, sigma, m):
    X = x - m
    Y = y - m
    return X * X - Y * Y + x, (2 * sigma) * X * Y + y


def round_model(s, i, signs, p, m=None, keys=None):
    """One round of the model.  `signs` yields five values in {+1, -1}."""
    if m is None:
        m = p // 2
    A, sh = (keys or ref.KEYS)[i]
    A = [x % p for x in A]
    a, b, c, d = s
    a, b, c, d = (a * A[0] + b * A[2], a * A[1] + b * A[3],
                  c * A[0] + d * A[2], c * A[1] + d * A[3])
    for _ in range(4):
        fx, fy = fold(c, d, next(signs), m)
        a, b, c, d = c, d, a + fx, b + fy
    fx, fy = fold(b, d, next(signs), m)
    a2 = a + c * 196883 + fx
    b2 = b + d * 744
    c2 = c + a2 * 143 + fy
    d2 = d + b2 * 168
    ra = pow(2, sh, p)
    rd = pow(ra, -1, p)
    return a2 * ra, b2, c2, d2 * rd


# ---------------------------------------------------------------- the real round, with its signs

def real_round_signs(s, i, out):
    """v1.0's real round (true signs, true XORs) on Python ints; appends the five signs."""
    P, M = ref.P, ref.M
    A, sh = ref.KEYS[i]

    def sg(x, y):
        return (1 if x >= M else -1) * (1 if y >= M else -1)

    s = ref.sl2(s, A)
    for _ in range(4):
        out.append(sg(s[2], s[3]))
        s = ref.feistel(s)
    out.append(sg(s[1], s[3]))
    return ref.rotate(ref.cross_mix(s), sh)


def real_perm_signs(s):
    out = []
    for i in range(ref.R):
        s = real_round_signs(s, i, out)
    return s, out
