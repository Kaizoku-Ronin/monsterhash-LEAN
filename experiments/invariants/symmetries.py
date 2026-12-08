"""S4 and S5: hidden symmetries and sign partitions of v1.0's maps at p = 2^127 - 1.

S4  Structured symmetries.  For a map R and a candidate affine map phi, is R o phi o R^-1
    affine, i.e. R(phi(x)) = psi(R(x)) for some affine psi and every x?  Candidates phi
    are built from the design's own building blocks:
      - any permutation of the four words (24), combined with
      - per word: identity, negation x -> -x, or the fold's mirror x -> -1 - x,
        the reflection about m = (p - 1)/2 (3^4 = 81 choices);
      - multiplication of every word by 2^j, j = 1..126 (a rotation of all words).
    That is 2,070 candidates per map, the identity included.  psi is fitted on 8 random
    states by exact linear algebra over F_p (an affine map of F_p^4 has 20 unknowns, 5
    per output word) and any fit is confirmed on 24 more.

S5  Sign partitions.  The fold sees each word only through |x - m|, so the natural
    non-affine partition of the state is by which half, x >= m or x < m, each word lies
    in: 16 blocks.  For each map, 4,096 random states give a 16 x 16 table of input
    block against output block; a chi-square test (225 degrees of freedom) asks whether
    the output block depends on the input block.
"""
import itertools
import math
import random
import time

import flint

from model import Model

MODEL = Model(127)
P = MODEL.P
CTX = flint.fmpz_mod_ctx(P)
MAPS = ['F1', 'F2', 'F3', 'F4'] + [f'R{i}' for i in range(16)] + ['PERM']


def word_maps():
    return [lambda x: x, lambda x: (-x) % P, lambda x: (-1 - x) % P]


def candidates():
    wm = word_maps()
    out = []
    for perm in itertools.permutations(range(4)):
        for eps in itertools.product(range(3), repeat=4):
            out.append((f'perm={perm} eps={eps}',
                        lambda x, perm=perm, eps=eps: tuple(wm[eps[v]](x[perm[v]]) for v in range(4))))
    for j in range(1, 127):
        f = pow(2, j, P)
        out.append((f'scale 2^{j}', lambda x, f=f: tuple(v * f % P for v in x)))
    return out


def affine_fit(Y, Y2):
    A = flint.fmpz_mod_mat([list(y) + [1] for y in Y], CTX)
    AB = flint.fmpz_mod_mat([list(y) + [1] + list(z) for y, z in zip(Y, Y2)], CTX)
    return AB.rank() == A.rank()


def s4(rng):
    cands = candidates()
    print(f'S4: {len(cands)} candidate symmetries per map (identity included)')
    for name in MAPS:
        xs = [tuple(rng.randrange(P) for _ in range(4)) for _ in range(32)]
        ys = [MODEL.apply(name, x) for x in xs]
        found = []
        for label, phi in cands:
            Y2 = [MODEL.apply(name, phi(x)) for x in xs[:8]]
            if not affine_fit(ys[:8], Y2):
                continue
            Y2 += [MODEL.apply(name, phi(x)) for x in xs[8:]]
            if affine_fit(ys, Y2):
                found.append(label)
        nontriv = [f for f in found if f != 'perm=(0, 1, 2, 3) eps=(0, 0, 0, 0)']
        extra = f': {nontriv[:3]}' if nontriv else ''
        print(f'  {name:5s} {len(nontriv)} nontrivial{extra}')


def s5(rng, n=4096):
    print(f'S5: input half-pattern against output half-pattern, {n} states per map')
    M = MODEL.M
    for name in MAPS:
        tab = [[0] * 16 for _ in range(16)]
        for _ in range(n):
            x = tuple(rng.randrange(P) for _ in range(4))
            y = MODEL.apply(name, x)
            i = sum((x[v] >= M) << v for v in range(4))
            o = sum((y[v] >= M) << v for v in range(4))
            tab[i][o] += 1
        rows = [sum(r) for r in tab]
        cols = [sum(tab[i][o] for i in range(16)) for o in range(16)]
        chi2 = sum((tab[i][o] - rows[i] * cols[o] / n) ** 2 / (rows[i] * cols[o] / n)
                   for i in range(16) for o in range(16) if rows[i] and cols[o])
        df = 225
        z = (chi2 - df) / math.sqrt(2 * df)
        print(f'  {name:5s} chi2 = {chi2:9.1f}  z = {z:+7.2f}')


if __name__ == '__main__':
    t0 = time.time()
    rng = random.Random(20261204)
    s4(rng)
    s5(rng)
    print(f'done in {time.time() - t0:.0f} s')
