"""Case tree for Theorem G: split fold types 0..3 then the cross-mix type; stop when the
assigned types are contradictory (linear algebra) or a certificate's facts are all assigned."""
import pickle, random
from pat2 import solve_space, P
certs, pat_cert, cert_total = pickle.load(open('certs.pkl', 'rb'))
rnd = random.Random(5)

def feasible_partial(A):
    """A: dict fold index (0..3) -> type in NXYS, 'x' -> S/X/Y. Unassigned folds are unconstrained."""
    names = ['w1', 'w2', 'u1', 'u2']; eidx = {}
    for j in range(4):
        if A.get(j) != 'N' and A.get(j) not in ('X', 'Y'):   # S or unassigned: free output
            eidx[j] = len(names); names += [f'e{j}x', f'e{j}y']
    n = len(names)
    def vec(i): v = [0] * n; v[i] = 1; return v
    def add(a, b): return [(x + y) % P for x, y in zip(a, b)]
    d = {-1: (vec(0), vec(1)), 0: (vec(2), vec(3))}; e = {}; eqs = []
    for j in range(4):
        dj = d[j]; t = A.get(j)
        if j in eidx: ej = (vec(eidx[j]), vec(eidx[j] + 1))
        else:
            ej = dj
            if t == 'N': eqs += [dj[0], dj[1]]
            if t == 'X': eqs += [dj[1]]
            if t == 'Y': eqs += [dj[0]]
        e[j] = ej; d[j + 1] = (add(d[j - 1][0], ej[0]), add(d[j - 1][1], ej[1]))
    beta = d[3][1]; gamma = d[4][1]; tx = A.get('x')
    if tx == 'X': eqs += [gamma]
    if tx == 'Y': eqs += [beta]
    basis = solve_space(n, eqs)
    if not basis: return False
    ev = lambda lin, x: sum(a * b for a, b in zip(lin, x)) % P
    for _ in range(300):
        coef = [rnd.randrange(P) for _ in basis]
        x = [sum(c * b[i] for c, b in zip(coef, basis)) % P for i in range(n)]
        ok = True
        for j in range(4):
            dx, dy = ev(d[j][0], x), ev(d[j][1], x); t = A.get(j)
            if t == 'X': ok &= dx != 0
            if t == 'Y': ok &= dy != 0
            if t == 'S':
                ex, ey = ev(e[j][0], x), ev(e[j][1], x)
                mirror = (dy == 0 and (ex, ey) == (dx, dy)) or (dx == 0 and (ex, ey) == (dx, dy))
                ok &= (dx, dy) != (0, 0) and not mirror
                if dx == 0: ok &= ex != 0
                if dy == 0: ok &= ex != dx
            if t is None and (dx, dy) == (0, 0):   # live: no difference in, none out
                ex, ey = ev(e[j][0], x), ev(e[j][1], x)
                ok &= (ex, ey) == (0, 0)
        b, g = ev(beta, x), ev(gamma, x)
        ok &= (b, g) != (0, 0)
        if tx == 'X': ok &= b != 0
        if tx == 'Y': ok &= g != 0
        if ok: return True
    return False

def facts_of_A(A):
    fs = set()
    for j in range(4):
        if A.get(j) in ('S', 'X', 'Y'): fs.add(f"{A[j]}{j}")
    if A.get('x'): fs.add('X' + A['x'])
    return fs

def full(A): return all(j in A for j in range(4)) and 'x' in A
def pattern(A): return ''.join(A[j] for j in range(4)) + '|' + A['x']

def build(A, order):
    if not feasible_partial(A): return ('INF',)
    fs = facts_of_A(A)
    best = None
    for name, (tot, cf) in cert_total.items():
        need = set(cf)
        if 'EQ15' in need:
            if not full(A) or pat_cert.get(pattern(A)) != name: continue
            need = need - {'EQ15'}
        if need <= fs and (best is None or tot < cert_total[best][0]): best = name
    if best: return ('CERT', best)
    var = order[len(A)] if len(A) < len(order) else None
    if var is None:
        raise RuntimeError(f"no certificate for {A}")
    kids = {}
    for t in (['N', 'X', 'Y', 'S'] if var != 'x' else ['S', 'X', 'Y']):
        B = dict(A); B[var] = t
        kids[t] = build(B, order)
    return ('SPLIT', var, kids)

order = [0, 1, 2, 3, 'x']
tree = build({}, order)
def count(t):
    if t[0] != 'SPLIT': return {t[0]: 1}
    c = {}
    for k in t[2].values():
        for a, b in count(k).items(): c[a] = c.get(a, 0) + b
    return c
print(count(tree))
pickle.dump(tree, open('tree.pkl', 'wb'))
