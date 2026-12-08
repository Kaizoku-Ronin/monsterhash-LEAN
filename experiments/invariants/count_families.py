# Count planes in F_p^4 satisfying the OneStep predicate exactly as defined in ShapeSteps.lean,
# and compare with 2p^3 + 3p^2 (and with the exhaustive-search counts 833 at p=7, 62465 at p=31).
import itertools, sys

def rref_2d(p):
    """All 2-dim subspaces of F_p^4 as RREF bases (u, v)."""
    subs = []
    for piv in itertools.combinations(range(4), 2):
        i, j = piv
        free_u = [k for k in range(4) if k > i and k != j]
        free_v = [k for k in range(4) if k > j]
        for fu in itertools.product(range(p), repeat=len(free_u)):
            for fv in itertools.product(range(p), repeat=len(free_v)):
                u = [0]*4; v = [0]*4
                u[i] = 1; v[j] = 1
                for k, x in zip(free_u, fu): u[k] = x
                for k, x in zip(free_v, fv): v[k] = x
                subs.append((tuple(u), tuple(v), piv))
    return subs

def in_span(e, u, v, p):
    for s in range(p):
        for t in range(p):
            if all((s*u[k] + t*v[k] - e[k]) % p == 0 for k in range(4)):
                return True
    return False

def onestep(r, u, v, p):
    m = p // 2
    A, B, C, D = 0, 1, 2, 3
    f1 = u[C] == 0 and u[D] == 0 and v[C] == 0 and v[D] == 0
    hasA = in_span((1,0,0,0), u, v, p)
    hasB = in_span((0,1,0,0), u, v, p)
    f2 = False
    for w1 in range(1, p):
        for w2 in range(p):
            if (w1*w1 - w2*w2) % p == 0 and (u[C]*w2 - u[D]*w1) % p == 0 and (v[C]*w2 - v[D]*w1) % p == 0 and hasB:
                f2 = True
    f3 = r[C] == m and u[C] == 0 and v[C] == 0 and hasA
    f4 = r[D] == m and u[D] == 0 and v[D] == 0 and hasA
    return f1 or f2 or f3 or f4

def count(p):
    n = 0
    for (u, v, piv) in rref_2d(p):
        nonpiv = [k for k in range(4) if k not in piv]
        for vals in itertools.product(range(p), repeat=2):
            r = [0]*4
            for k, x in zip(nonpiv, vals): r[k] = x
            if onestep(tuple(r), u, v, p):
                n += 1
    return n

for p in [int(a) for a in sys.argv[1:]]:
    c = count(p)
    print(f"p={p}: OneStep planes = {c}, 2p^3+3p^2 = {2*p**3+3*p**2}, match = {c == 2*p**3+3*p**2}")
