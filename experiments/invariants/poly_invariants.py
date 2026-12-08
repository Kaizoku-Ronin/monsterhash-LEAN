"""S3: low-degree polynomial invariants of v1.0's maps at p = 2^127 - 1.

For a map R on F_p^4 and a degree bound d, two searches, each a linear system over F_p
solved exactly (python-flint):

  T1  invariants   g(R(x)) = g(x) + c for every x, g of degree <= d without constant term
                   (the nonlinear invariants of Todo, Leander and Sasaki, over F_p);
  T2  relations    g(R(x)) = h(x) for every x, g and h of degree <= d
                   (g = h = 1 always works; any other solution is a low-degree relation
                   between input and output, the polynomial form of a subspace trail).

Each search evaluates R on N = (unknowns + 20) random states.  A solution of the sampled
system that is not an identity survives the 20 extra rows only with probability about
p^-20, and every solution found is checked again on 20 fresh states.

Maps: F1-F4 (one to four Feistel steps), L0 (round 0's SL(2) step and rotation),
R0-R15 (the rounds), PERM (the 16-round permutation).
"""
import itertools
import random
import time

import flint

from model import Model

MODEL = Model(127)
P = MODEL.P
CTX = flint.fmpz_mod_ctx(P)
VARS = 'abcd'


def exponents(d, constant=True):
    E = [e for e in itertools.product(range(d + 1), repeat=4) if sum(e) <= d]
    E.sort(key=lambda e: (sum(e), [-v for v in e]))
    return E if constant else [e for e in E if sum(e)]


def monomials(x, E, d):
    pw = []
    for v in range(4):
        row = [1]
        for _ in range(d):
            row.append(row[-1] * x[v] % P)
        pw.append(row)
    return [pw[0][e[0]] * pw[1][e[1]] % P * pw[2][e[2]] % P * pw[3][e[3]] % P for e in E]


def nullspace(rows, n):
    R, rank = flint.fmpz_mod_mat(rows, CTX).rref()
    R = [[int(v) for v in row] for row in R.tolist()[:rank]]
    piv = [next(j for j in range(n) if row[j]) for row in R]
    basis = []
    for f in (j for j in range(n) if j not in piv):
        v = [0] * n
        v[f] = 1
        for row, pj in zip(R, piv):
            v[pj] = (-row[f]) % P
        basis.append(v)
    return basis


def show(coeffs, E, var_names):
    terms = []
    for c, e in zip(coeffs, E):
        if not c:
            continue
        c = c if c < P // 2 else c - P
        mono = ' '.join(f'{var_names[v]}^{e[v]}' if e[v] > 1 else var_names[v]
                        for v in range(4) if e[v]) or '1'
        terms.append(f'{c}*{mono}' if abs(c) < 1 << 20 else f'({hex(c % P)})*{mono}')
    return ' + '.join(terms) or '0'


def search(name, d, kind, rng):
    if kind == 'T1':
        E = exponents(d, constant=False)
        n = len(E) + 1
    else:
        E = exponents(d)
        n = 2 * len(E)
    rows = []
    for _ in range(n + 20):
        x = tuple(rng.randrange(P) for _ in range(4))
        y = MODEL.apply(name, x)
        my, mx = monomials(y, E, d), monomials(x, E, d)
        if kind == 'T1':
            rows.append([(u - v) % P for u, v in zip(my, mx)] + [P - 1])
        else:
            rows.append(my + [(P - v) % P for v in mx])
    basis = nullspace(rows, n)
    for v in basis:                              # re-check on fresh states
        for _ in range(20):
            x = tuple(rng.randrange(P) for _ in range(4))
            y = MODEL.apply(name, x)
            my, mx = monomials(y, E, d), monomials(x, E, d)
            if kind == 'T1':
                val = sum(c * (u - w) for c, u, w in zip(v, my, mx)) - v[-1]
            else:
                val = sum(c * u for c, u in zip(v, my + [(P - w) % P for w in mx]))
            assert val % P == 0, (name, d, kind)
    nontrivial = len(basis) - (1 if kind == 'T2' else 0)
    return nontrivial, basis, E


def main():
    rng = random.Random(20261204)
    t0 = time.time()
    print('Calibration: maps known to carry low-degree structure')
    for d in (1, 2):
        k, basis, E = search('L0', d, 'T1', rng)
        print(f'  T1 L0  d={d}: {k} invariants')
        for v in basis[:4]:
            print('       g =', show(v[:-1], E, VARS), ' (c =', v[-1], ')')
    for name in ('F1', 'F2', 'F3', 'F4'):
        for d in (1, 2):
            k, _, _ = search(name, d, 'T2', rng)
            print(f'  T2 {name}  d={d}: {k} nontrivial relations')
    print('Rounds and the permutation')
    for name in [f'R{i}' for i in range(16)] + ['PERM']:
        out = []
        for d in (1, 2, 3, 4):
            k1, _, _ = search(name, d, 'T1', rng)
            k2, _, _ = search(name, d, 'T2', rng)
            out.append(f'd={d}: T1 {k1}, T2 {k2}')
        print(f'  {name:5s} ' + ';  '.join(out))
    for name in ('R0', 'PERM'):
        k1, _, _ = search(name, 6, 'T1', rng)
        k2, _, _ = search(name, 6, 'T2', rng)
        print(f'  {name:5s} d=6: T1 {k1}, T2 {k2}  (T2: {2 * len(exponents(6))} unknowns)')
    print(f'done in {time.time() - t0:.0f} s')


if __name__ == '__main__':
    main()
