"""Derivations in terms of the Lean steps (coordinates n = 0..11: 2k = X k, 2k+1 = Y k;
fold j reads zs (j+1); the cross-mix fold reads (Y 4, Y 5) = coordinates 9, 11)."""
import heapq, itertools
from pat2 import feas

def fold_moves(T, Tx, branch):
    """Fact moves: (name, adds, cost, fact, nz_provided)."""
    mv = []
    for j in range(4):
        k = j + 1
        if T[j] == 'S': mv.append((f"pinS {j}", {2*k, 2*k+1}, 6, f"S{j}", set()))
        if T[j] == 'X': mv.append((f"lineX {j}", {2*k}, 1, f"X{j}", set()))
        if T[j] == 'Y': mv.append((f"lineY {j}", {2*k+1}, 1, f"Y{j}", {k}))
    if Tx == 'S': mv.append(("pinXS", {9, 11}, 6, "XS", set()))
    if Tx == 'X': mv.append(("lineXX", {9}, 1, "XX", {4}))
    if Tx == 'Y': mv.append(("lineXY", {11}, 1, "XY", set()))
    return mv

def nz_sources(T, Tx, branch):
    src = {}
    for j in range(4):
        if T[j] == 'Y': src[j + 1] = f"Y{j}"
    if Tx == 'X': src[4] = "XX"
    if branch == 'nz': src[4] = "BRnz"
    return src

def rule_moves(K, nzs, branch, eq15):
    k_ = lambda n: n in K
    out = []
    for k in range(4):
        X0, Y0, X1, Y1, X2, Y2 = 2*k, 2*k+1, 2*k+2, 2*k+3, 2*k+4, 2*k+5
        if k_(X0) and k_(X1) and k_(Y1) and not k_(X2): out.append((f"fwdX {k}", X2, 1, set()))
        if k_(Y0) and k_(X1) and k_(Y1) and not k_(Y2): out.append((f"fwdY {k}", Y2, 1, set()))
        if k_(X2) and k_(X1) and k_(Y1) and not k_(X0): out.append((f"bwdX {k}", X0, 1, set()))
        if k_(Y2) and k_(X1) and k_(Y1) and not k_(Y0): out.append((f"bwdY {k}", Y0, 1, set()))
        if k_(Y0) and k_(Y2) and k_(Y1) and (k + 1) in nzs and not k_(X1):
            out.append((f"rowF2 {k}", X1, 2, {k + 1}))
        if k_(X0) and k_(X2) and k_(Y1) and not k_(X1): out.append((f"rowF1 {k}", X1, 2, set()))
        if k_(X0) and k_(X2) and k_(X1) and not k_(Y1): out.append((f"colF1 {k}", Y1, 2, set()))
        if k_(X0) and k_(Y0) and k_(X2) and k_(Y2) and not k_(X1): out.append((f"preX {k}", X1, 8, set()))
    for k in range(3):
        if k_(2*k) and k_(2*k+1) and k_(2*k+3) and (k+1) in nzs and k_(2*k+7) and not k_(2*k+2):
            out.append((f"RCf {k}", 2*k+2, 12, {k + 1}))
        if k_(2*k+6) and k_(2*k+7) and k_(2*k+5) and (k+2) in nzs and k_(2*k+1) and not k_(2*k+4):
            out.append((f"RCb {k}", 2*k+4, 12, {k + 2}))
        if k_(2*k) and k_(2*k+2) and k_(2*k+5) and k_(2*k+7) and not k_(2*k+3):
            out.append((f"CQf {k}", 2*k+3, 4, set()))
        if k_(2*k+6) and k_(2*k+7) and k_(2*k+3) and (k+1) in nzs and k_(2*k+1) and not k_(2*k+4):
            out.append((f"NQb1 {k}", 2*k+4, 16, {k + 1}))
        if k_(2*k+4) and k_(2*k+6) and k_(2*k+3) and k_(2*k+1) and not k_(2*k+5):
            out.append((f"NQb2 {k}", 2*k+5, 4, set()))
    if branch == 'm' and k_(9) and k_(11) and not k_(7): out.append(("Mstep", 7, 1, set()))
    if k_(3) and k_(5) and k_(9) and k_(11) and 2 in nzs and 4 in nzs and not k_(7):
        out.append(("YNYstep", 7, 32, {2, 4}))
    if eq15 and all(k_(n) for n in (3, 4, 6, 7, 8, 11)) and not k_(5):
        out.append(("col2step", 5, 4, set()))
    return out

def final(K):
    for k in range(5):
        if {2*k, 2*k+1, 2*k+2, 2*k+3} <= K: return k
    return None

def eq15_ok(T, Tx):
    # Y1 = Y5 holds when fold 0 is a Y line and the cross-mix is a Y line with the same difference
    return T[0] == 'Y' and Tx == 'Y' and T in ('YNSX', 'YXSN', 'YXSX')

def search(T, Tx, branch):
    fm = fold_moves(T, Tx, branch)
    src = nz_sources(T, Tx, branch)
    eq15 = eq15_ok(T, Tx)
    start = (1, 0, frozenset(), (), frozenset())
    pq = [start]; seen = {}; cnt = 0
    while pq:
        c, _, K, steps, facts = heapq.heappop(pq)
        if final(K) is not None:
            return c, list(steps) + [f"final {final(K)}"], facts
        key = (K, facts)
        if seen.get(K, 1e18) <= c: continue
        seen[K] = c
        nzs = set()
        for kk, f in src.items():
            nzs.add(kk)
        for name, adds, cost, fact, _ in fm:
            if not adds <= K:
                cnt += 1
                heapq.heappush(pq, (c * cost, cnt, K | adds, steps + (name,), facts | {fact}))
        for name, n, cost, needs in rule_moves(K, nzs, branch, eq15):
            nf = facts | {src[kk] for kk in needs}
            if name == 'col2step': nf = nf | {"EQ15"}
            cnt += 1
            heapq.heappush(pq, (c * cost, cnt, K | {n}, steps + (name,), nf))
    return None, None, None

def derive(T, Tx):
    plain = ('-',) + search(T, Tx, '-')
    nz4 = (T[3] == 'Y') or Tx == 'X'
    if plain[1] is not None or Tx != 'S' or nz4:
        return [plain]
    return [(br,) + search(T, Tx, br) for br in ('nz', 'm')]

if __name__ == '__main__':
    res = {}
    for T, Tx in feas:
        res[T + '|' + Tx] = derive(T, Tx)
    stuck = [p for p, out in res.items() if any(c is None for _, c, _, _ in out)]
    print("patterns", len(res), "stuck", stuck)
    tot = {p: sum(c for _, c, _, _ in out) for p, out in res.items() if p not in stuck}
    print("max", max(tot.values()), sorted(tot.items(), key=lambda kv: -kv[1])[:8])
    certs = {}
    for p, out in res.items():
        key = tuple((br, tuple(st), tuple(sorted(f))) for br, c, st, f in out)
        certs.setdefault(key, []).append(p)
    print("distinct certificates:", len(certs))
    import pickle; pickle.dump(res, open('res3.pkl', 'wb'))
