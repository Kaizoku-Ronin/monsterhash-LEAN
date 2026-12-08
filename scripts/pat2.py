"""Feasible one-round patterns through the cross-mix, with the emptiness rules for small folds:
an active fold with input (0,b) has output e.x != 0, and with input (a,0) has e.x != a
(otherwise E1 forces the mirror line, whose output is the mirror pair)."""
import itertools, random
P = 1000003
rnd = random.Random(11)

def solve_space(nvars, eqs):
    rows = [r[:] for r in eqs]; piv = []; r = 0
    for c in range(nvars):
        pr = next((i for i in range(r, len(rows)) if rows[i][c] % P), None)
        if pr is None: continue
        rows[r], rows[pr] = rows[pr], rows[r]
        inv = pow(rows[r][c], P - 2, P); rows[r] = [(x * inv) % P for x in rows[r]]
        for i in range(len(rows)):
            if i != r and rows[i][c] % P:
                f = rows[i][c]; rows[i] = [(a - f * b) % P for a, b in zip(rows[i], rows[r])]
        piv.append(c); r += 1
    free = [c for c in range(nvars) if c not in piv]
    basis = []
    for fc in free:
        v = [0] * nvars; v[fc] = 1
        for i, pc in enumerate(piv): v[pc] = (-rows[i][fc]) % P
        basis.append(v)
    return basis

def setup(T, Tx):
    names = ['w1', 'w2', 'u1', 'u2']; eidx = {}
    for j in range(4):
        if T[j] == 'S': eidx[j] = len(names); names += [f'e{j}x', f'e{j}y']
    n = len(names)
    def vec(i): v = [0] * n; v[i] = 1; return v
    def add(a, b): return [(x + y) % P for x, y in zip(a, b)]
    d = {-1: (vec(0), vec(1)), 0: (vec(2), vec(3))}; e = {}; eqs = []
    for j in range(4):
        dj = d[j]
        if T[j] == 'S': ej = (vec(eidx[j]), vec(eidx[j] + 1))
        else:
            ej = dj
            if T[j] == 'N': eqs += [dj[0], dj[1]]
            if T[j] == 'X': eqs += [dj[1]]
            if T[j] == 'Y': eqs += [dj[0]]
        e[j] = ej; d[j + 1] = (add(d[j - 1][0], ej[0]), add(d[j - 1][1], ej[1]))
    beta = d[3][1]; gamma = d[4][1]
    if Tx == 'X': eqs += [gamma]
    if Tx == 'Y': eqs += [beta]
    return n, d, e, beta, gamma, eqs

def feasible(T, Tx, tries=300):
    n, d, e, beta, gamma, eqs = setup(T, Tx)
    basis = solve_space(n, eqs)
    if not basis: return False
    ev = lambda lin, x: sum(a * b for a, b in zip(lin, x)) % P
    for _ in range(tries):
        coef = [rnd.randrange(P) for _ in basis]
        x = [sum(c * b[i] for c, b in zip(coef, basis)) % P for i in range(n)]
        ok = True
        for j in range(4):
            dx, dy = ev(d[j][0], x), ev(d[j][1], x)
            if T[j] == 'X': ok &= dx != 0
            if T[j] == 'Y': ok &= dy != 0
            if T[j] == 'S':
                ex, ey = ev(e[j][0], x), ev(e[j][1], x)
                mirror = (dy == 0 and (ex, ey) == (dx, dy)) or (dx == 0 and (ex, ey) == (dx, dy))
                ok &= (dx, dy) != (0, 0) and not mirror
                if dx == 0: ok &= ex != 0          # input (0,b): output x-part nonzero
                if dy == 0: ok &= ex != dx         # input (a,0): output x-part != a
        b, g = ev(beta, x), ev(gamma, x)
        ok &= (b, g) != (0, 0)
        if Tx == 'X': ok &= b != 0
        if Tx == 'Y': ok &= g != 0
        if ok: return True
    return False

feas = [(''.join(T), Tx) for T in itertools.product('NSXY', repeat=4) for Tx in 'SXY' if feasible(''.join(T), Tx)]
if __name__ == '__main__':
    print(len(feas), "feasible trail shapes through the cross-mix")
