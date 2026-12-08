"""Emit MonsterHash/Certs.lean (one theorem per distinct derivation) and the case tree
of Theorem G."""
import pickle, itertools, random
import finder3 as F3
from pat2 import feas, solve_space, setup, P
res = pickle.load(open('res3.pkl', 'rb'))

FACT_HYP = {
    'S0': ('hS0', 'Small τ.Δ τ.e₀'), 'S1': ('hS1', 'Small τ.D₁ τ.e₁'),
    'S2': ('hS2', 'Small τ.D₂ τ.e₂'), 'S3': ('hS3', 'Small τ.D₃ τ.e₃'),
    'X0': ('hX0', 'VLine τ.Δ τ.e₀'), 'X1': ('hX1', 'VLine τ.D₁ τ.e₁'),
    'X2': ('hX2', 'VLine τ.D₂ τ.e₂'), 'X3': ('hX3', 'VLine τ.D₃ τ.e₃'),
    'Y0': ('hY0', 'HLine τ.Δ τ.e₀'), 'Y1': ('hY1', 'HLine τ.D₁ τ.e₁'),
    'Y2': ('hY2', 'HLine τ.D₂ τ.e₂'), 'Y3': ('hY3', 'HLine τ.D₃ τ.e₃'),
    'XS': ('hXS', 'XmS τ e₄'), 'XX': ('hXX', 'XmX τ e₄'), 'XY': ('hXY', 'XmY τ e₄'),
    'EQ15': ('hEq', 'τ.Δ.d = τ.D₄.d'),
}
ORDER = ['S0', 'S1', 'S2', 'S3', 'X0', 'X1', 'X2', 'X3', 'Y0', 'Y1', 'Y2', 'Y3', 'XS', 'XX', 'XY', 'EQ15']

def nz_term(k, facts, branch):
    if k == 4:
        if branch == 'nz': return 'nzBR'
        if 'Y3' in facts: return 'nzY3 hY3'
        if 'XX' in facts: return 'nzXX hXX'
        raise ValueError('no source for nz 4')
    return f'nzY{k-1} hY{k-1}'

def facts_of(steps, branch):
    fs = set()
    for st in steps:
        w = st.split()
        if w[0] == 'pinS': fs.add(f"S{w[1]}")
        elif w[0] == 'lineX': fs.add(f"X{w[1]}")
        elif w[0] == 'lineY': fs.add(f"Y{w[1]}")
        elif w[0] == 'pinXS': fs.add('XS')
        elif w[0] == 'lineXX': fs.add('XX')
        elif w[0] == 'lineXY': fs.add('XY')
        elif w[0] == 'col2step': fs |= {'EQ15', 'Y0', 'XY'}
    return fs

def nz_needed(steps):
    need = set()
    for st in steps:
        w = st.split(); k = int(w[1]) if len(w) > 1 and w[1].isdigit() else None
        if w[0] == 'rowF2': need.add(k + 1)
        if w[0] == 'RCf': need.add(k + 1)
        if w[0] == 'RCb': need.add(k + 2)
        if w[0] == 'NQb1': need.add(k + 1)
        if w[0] == 'YNYstep': need |= {2, 4}
    return need

def chain(steps, facts, branch, Bexpr):
    """Lean tactic lines building the count; returns (lines, count)."""
    L = [f"have I0 := img_nil (fun U => FollowsXM τ e₄ U ∧ {Bexpr})"]
    cnt = 1; i = 0
    for st in steps:
        w = st.split(); op = w[0]
        prev = f"I{i}"; i += 1; cur = f"I{i}"
        d = "(by decide)"
        if op == 'pinS':
            L.append(f"have {cur} := pin{w[1]} {prev} hS{w[1]}"); cnt *= 6
        elif op == 'pinXS':
            L.append(f"have {cur} := pinXS {prev} hXS"); cnt *= 6
        elif op == 'lineX':
            L.append(f"have {cur} := img_cons {prev} (lineX{w[1]} hX{w[1]})")
        elif op == 'lineY':
            L.append(f"have {cur} := img_cons {prev} (lineY{w[1]} hY{w[1]})")
        elif op == 'lineXX':
            L.append(f"have {cur} := img_cons {prev} (lineXX hXX)")
        elif op == 'lineXY':
            L.append(f"have {cur} := img_cons {prev} (lineXY hXY)")
        elif op in ('fwdX', 'fwdY', 'bwdX', 'bwdY'):
            L.append(f"have {cur} := img_cons {prev} ({op} {w[1]} {d} {d} {d} {d})")
        elif op == 'rowF2':
            k = int(w[1])
            L.append(f"have {cur} := img_cons {prev} (rowF2 {k} {d} {d} {d} {d} ({nz_term(k+1, facts, branch)}))"); cnt *= 2
        elif op in ('rowF1', 'colF1'):
            L.append(f"have {cur} := img_cons {prev} ({op} {w[1]} {d} {d} {d} {d})"); cnt *= 2
        elif op == 'preX':
            L.append(f"have {cur} := img_cons {prev} (preX {w[1]} {d} {d} {d} {d} {d})"); cnt *= 8
        elif op == 'RCf':
            k = int(w[1])
            L.append(f"have {cur} := img_cons {prev} (RCf {k} {d} {d} {d} {d} {d} ({nz_term(k+1, facts, branch)}))"); cnt *= 12
        elif op == 'RCb':
            k = int(w[1])
            L.append(f"have {cur} := img_cons {prev} (RCb {k} {d} {d} {d} {d} {d} ({nz_term(k+2, facts, branch)}))"); cnt *= 12
        elif op == 'CQf':
            L.append(f"have {cur} := img_cons {prev} (CQf {w[1]} {d} {d} {d} {d} {d})"); cnt *= 4
        elif op == 'NQb1':
            k = int(w[1])
            L.append(f"have {cur} := img_cons {prev} (NQb1 {k} {d} {d} {d} {d} {d} ({nz_term(k+1, facts, branch)}))"); cnt *= 16
        elif op == 'NQb2':
            L.append(f"have {cur} := img_cons {prev} (NQb2 {w[1]} {d} {d} {d} {d} {d})"); cnt *= 4
        elif op == 'Mstep':
            L.append(f"have {cur} := img_cons {prev} (Mstep {d} {d} (fun U hU => Decidable.byContradiction (fun h => hU.2 h)))")
        elif op == 'YNYstep':
            L.append(f"have {cur} := img_cons {prev} (YNYstep {d} {d} {d} {d} ({nz_term(2, facts, branch)}) ({nz_term(4, facts, branch)}))"); cnt *= 32
        elif op == 'col2step':
            L.append(f"have {cur} := img_cons {prev} (col2step {d} {d} {d} {d} {d} {d} (eq15 hY0 hXY hEq))"); cnt *= 4
        elif op == 'final':
            k = int(w[1]); i -= 1
            L.append(f"exact (img_final I{i} {k} {d} {d} {d} {d} {d}).le {d}")
        else:
            raise ValueError(op)
    return L, cnt

# distinct certificates
certs = {}; pat_cert = {}
for p, out in res.items():
    key = tuple((br, tuple(st)) for br, c, st, f in out)
    if key not in certs:
        allf = set()
        for br, c, st, f in out:
            allf |= set(f) - {'BRnz'}
        certs[key] = (f"cert{len(certs)}", allf, out)
    pat_cert[p] = certs[key][0]

def emit_cert(name, facts, out):
    hyps = ' '.join(f"({FACT_HYP[f][0]} : {FACT_HYP[f][1]})" for f in ORDER if f in facts)
    lines = []
    if len(out) == 1:
        br, c, st, _ = out[0]
        body, cnt = chain(st, facts, '-', 'True')
        total = cnt
        lines.append("  apply AtMost.of_and_true")
        lines += ["  " + l for l in body]
    else:
        parts = []
        for br, c, st, _ in out:
            B = 'ctr (Y U 4) ≠ 0' if br == 'nz' else '¬(ctr (Y U 4) ≠ 0)'
            body, cnt = chain(st, facts, br, B)
            parts.append((br, B, body, cnt))
        total = sum(pc[3] for pc in parts)
        for br, B, body, cnt in parts:
            lines.append(f"  have h{br} : AtMost (fun U => FollowsXM τ e₄ U ∧ {B}) {cnt} := by")
            lines += ["    " + l for l in body]
        lines.append(f"  exact (AtMost.split (fun U => ctr (Y U 4) ≠ 0) hnz hm).le (by decide)")
    head = f"theorem {name} (τ : Trail p) (e₄ : F × F) {hyps} :\n    AtMost (FollowsXM τ e₄) {total} := by"
    return head + "\n" + "\n".join(lines) + "\n", total

out_lines = ['''/-
Theorem G, the certificates: one count per distinct derivation.  Each theorem bounds the
right pairs of every trail whose folds have the listed types.  Generated by
`gen.py` from the derivation search (`finder3.py`); every step is a lemma of
`Rules.lean` / `Rules2.lean` / `ThroughXM.lean`.
-/
import MonsterHash.ThroughXM

namespace MonsterHash.Certs
open MonsterHash MonsterHash.Fold MonsterHash.Round MonsterHash.Shortcut MonsterHash.TwoRounds
  MonsterHash.RightPairs MonsterHash.CrossMix MonsterHash.Poly MonsterHash.Know MonsterHash.Rules
  MonsterHash.ThroughXM

set_option linter.unusedSectionVars false

variable {p : Nat} [NeZero p] [Modulus p]
local notation "F" => Fin p

set_option maxRecDepth 4096
''']
cert_total = {}
for key, (name, facts, out) in certs.items():
    txt, tot = emit_cert(name, facts, out)
    cert_total[name] = (tot, facts)
    out_lines.append(txt)
out_lines.append("end MonsterHash.Certs\n")
open('../MonsterHash/Certs.lean', 'w').write('\n'.join(out_lines))
pickle.dump((certs, pat_cert, cert_total), open('certs.pkl', 'wb'))
print("certificates:", len(certs), " max count:", max(t for t, _ in cert_total.values()))
