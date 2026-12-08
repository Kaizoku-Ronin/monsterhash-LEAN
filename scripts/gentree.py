import pickle
certs, pat_cert, cert_total = pickle.load(open('certs.pkl', 'rb'))
tree = pickle.load(open('tree.pkl', 'rb'))
ORDER = ['S0', 'S1', 'S2', 'S3', 'X0', 'X1', 'X2', 'X3', 'Y0', 'Y1', 'Y2', 'Y3', 'XS', 'XX', 'XY', 'EQ15']
K = max(t for t, _ in cert_total.values())
UNF = "Small, Mirror, HLine, VLine, NoDiff, XmS, XmX, XmY"

def leaf_cert(name, A, ind):
    tot, facts = cert_total[name]
    args = []
    for f in ORDER:
        if f not in facts: continue
        if f == 'EQ15':
            args.append(f"(by simp only [{UNF}] at *; grind)")
        elif f[0] == 'X' and f[1] in 'SXY':
            args.append("tx")
        else:
            args.append(f"t{f[1]}")
    return [ind + f"exact ({name} τ e₄ {' '.join(args)}).le (by decide) _ hL hall"]

def emit(t, A, ind):
    if t[0] == 'INF':
        hs = ' '.join([f"t{j}" for j in range(4) if j in A] + (["tx"] if 'x' in A else [])
                      + [f"a{j}" for j in range(4) if A.get(j) == 'S'])
        # Mirror lines (types X, Y) carry one nonzero coordinate, `.2.1`.  When p is a
        # variable the ring solver cannot divide by 2 or 3, so supply 2x ≠ 0 and 3x ≠ 0.
        nz = [f"t{j}" for j in range(4) if A.get(j) in ('X', 'Y')] + \
             (["tx"] if A.get('x') in ('X', 'Y') else [])
        extra = "".join(f"have m{h} := Modulus.two_three_mul_ne {h}.2.1; " for h in nz)
        close = f"first | grind | ({extra}grind)" if nz else "grind"
        return [ind + "exfalso", ind + f"simp only [{UNF}] at {hs}", ind + close]
    if t[0] == 'CERT':
        return leaf_cert(t[1], A, ind)
    _, var, kids = t
    L = []
    if var == 'x':
        L.append(ind + "rcases xm_type τ e₄ hact with tx | tx | tx")
        for typ in ['S', 'X', 'Y']:
            B = dict(A); B['x'] = typ
            sub = emit(kids[typ], B, ind + "  ")
            L.append(ind + "· " + sub[0].lstrip()); L += sub[1:]
    else:
        j = var
        L.append(ind + f"rcases fold_type (live_of_sol s{j}) with t{j} | t{j} | t{j} | t{j}")
        for typ in ['N', 'X', 'Y', 'S']:
            B = dict(A); B[j] = typ
            sub = emit(kids[typ], B, ind + "  ")
            if typ == 'S':
                sub = [ind + "  " + f"have a{j} := small_axis t{j} s{j}"] + sub
            L.append(ind + "· " + sub[0].lstrip()); L += sub[1:]
    return L

body = emit(tree, {}, "    ")
txt = f'''/-
**Theorem G.**  Every one-round trail whose cross-mix fold sees a difference has at most
{K} right pairs (through the Feistel step and the cross-mix's fold; the XORs can only
remove pairs).  The case tree below is generated (`gentree.py`): it splits the four
Feistel folds and the cross-mix fold by type (no difference / vertical mirror line /
horizontal mirror line / small), closes contradictory type combinations by linear
algebra on the differences, and sends every other combination to a certificate in
`Certs.lean`.
-/
import MonsterHash.Certs

namespace MonsterHash.TheoremG
open MonsterHash MonsterHash.Fold MonsterHash.Round MonsterHash.Shortcut MonsterHash.TwoRounds
  MonsterHash.RightPairs MonsterHash.CrossMix MonsterHash.Poly MonsterHash.Know MonsterHash.Rules
  MonsterHash.ThroughXM MonsterHash.Certs

set_option linter.unusedSectionVars false
-- the case tree unfolds the same list of fold types everywhere; not every branch uses all of them
set_option linter.unusedSimpArgs false

variable {{p : Nat}} [NeZero p] [Modulus p]
local notation "F" => Fin p

/-- The trail's differences, as linear equations (all definitional). -/
theorem trail_eqs (τ : Trail p) :
    τ.D₁.a = τ.Δ.c ∧ τ.D₁.b = τ.Δ.d ∧ τ.D₁.c = τ.Δ.a + τ.e₀.1 ∧ τ.D₁.d = τ.Δ.b + τ.e₀.2 ∧
    τ.D₂.a = τ.D₁.c ∧ τ.D₂.b = τ.D₁.d ∧ τ.D₂.c = τ.D₁.a + τ.e₁.1 ∧ τ.D₂.d = τ.D₁.b + τ.e₁.2 ∧
    τ.D₃.a = τ.D₂.c ∧ τ.D₃.b = τ.D₂.d ∧ τ.D₃.c = τ.D₂.a + τ.e₂.1 ∧ τ.D₃.d = τ.D₂.b + τ.e₂.2 ∧
    τ.D₄.a = τ.D₃.c ∧ τ.D₄.b = τ.D₃.d ∧ τ.D₄.c = τ.D₃.a + τ.e₃.1 ∧ τ.D₄.d = τ.D₃.b + τ.e₃.2 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

set_option maxHeartbeats 4000000 in
/-- **Theorem G.**  For every Feistel trail `τ` whose cross-mix fold sees a difference and
every output difference `e₄` of that fold, at most {K} states follow `τ` through the
Feistel step and the cross-mix's fold. -/
theorem through_crossmix (τ : Trail p) (e₄ : F × F) (hact : ¬(τ.D₄.b = 0 ∧ τ.D₄.d = 0)) :
    AtMost (FollowsXM τ e₄) {K} := by
  intro L hL hall
  match L, hL, hall with
  | [], _, _ => simp
  | U₀ :: rest, hL, hall =>
    have hU₀ := hall U₀ (by simp)
    have s0 := sol0 hU₀
    have s1 := sol1 hU₀
    have s2 := sol2 hU₀
    have s3 := sol3 hU₀
    have lv0 := live_of_sol s0
    have lv1 := live_of_sol s1
    have lv2 := live_of_sol s2
    have lv3 := live_of_sol s3
    obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16⟩ := trail_eqs τ
''' + "\n".join(body) + '''

end MonsterHash.TheoremG
'''
TAIL = '''
/-! ## Every two-round trail -/

namespace MonsterHash.TheoremG
open MonsterHash MonsterHash.Fold MonsterHash.Round MonsterHash.Shortcut MonsterHash.TwoRounds
  MonsterHash.RightPairs MonsterHash.CrossMix MonsterHash.ThroughXM

set_option linter.unusedSectionVars false

variable {p : Nat} [NeZero p] [Modulus p]
local notation "F" => Fin p

/-- `S` is a right pair of a two-round trail: the pair `(S, S + Δ)` enters round 1's
Feistel step with difference `τ₁.Δ`, follows `τ₁` there and shows `e₄` at round 1's
cross-mix fold, enters round 2's Feistel step with difference `τ₂.Δ`, follows `τ₂` and
shows `e₄'` at round 2's cross-mix fold.  The XORs are not constrained: a trail that also
fixes them has fewer pairs. -/
def TwoRoundTrail (K₁ K₂ : Key p) (Δ : St p) (τ₁ : Trail p) (e₄ : F × F) (τ₂ : Trail p) (e₄' : F × F)
    (S : St p) : Prop :=
  sl2Step K₁.M (add S Δ) = add (sl2Step K₁.M S) τ₁.Δ ∧
  FollowsXM τ₁ e₄ (sl2Step K₁.M S) ∧
  sl2Step K₂.M (round K₁ (add S Δ)) = add (sl2Step K₂.M (round K₁ S)) τ₂.Δ ∧
  FollowsXM τ₂ e₄' (sl2Step K₂.M (round K₁ S))

theorem xorFree_of_inactive {τ : Trail p} {e₄ : F × F} {V : St p} (h : FollowsXM τ e₄ V)
    (hx : τ.D₄.b = 0 ∧ τ.D₄.d = 0) : xorFree (feistel4 V) (feistel4 (add V τ.Δ)) := by
  obtain ⟨_, _, _, k4⟩ := h.1.chain
  rw [k4]
  simp only [xorFree, add, hx.1, hx.2]
  constructor <;> grind

/-- **Every two-round trail has at most 1536 right pairs** among the p⁴ states (p⁴ ≈ 2²⁴⁴
at p = 2^61 − 1), for any valid first key, any second key with a sound linear part and any
nonzero input difference.  If a round's cross-mix fold sees a
difference, Theorem G bounds that round alone (the SL(2) step and the round are
bijections); if neither does, Theorem E gives 36. -/
theorem two_round_bound (K₁ K₂ : Key p) (hK₁ : K₁.Valid) (hK₂ : K₂.Lin) (Δ : St p)
    (hΔ : Δ ≠ ⟨0, 0, 0, 0⟩) (τ₁ τ₂ : Trail p) (e₄ e₄' : F × F) :
    AtMost (TwoRoundTrail K₁ K₂ Δ τ₁ e₄ τ₂ e₄') 1536 := by
  by_cases h1 : τ₁.D₄.b = 0 ∧ τ₁.D₄.d = 0
  · by_cases h2 : τ₂.D₄.b = 0 ∧ τ₂.D₄.d = 0
    · -- neither cross-mix sees a difference: Theorem E
      have hE := two_round_right_pairs K₁ K₂ hK₁ hK₂ Δ τ₂.Δ hΔ τ₂.e₀ τ₂.e₁ τ₂.e₂ τ₂.e₃
      refine (hE.mono ?_).le (by decide)
      intro S ⟨a1, f1, a2, f2⟩
      refine ⟨?_, a2, f2.1, ?_⟩
      · rw [a1]; exact xorFree_of_inactive f1 h1
      · rw [a2]; exact xorFree_of_inactive f2 h2
    · -- round 2's cross-mix sees a difference: Theorem G on round 2
      exact AtMost.of_inj (fun S => sl2Step K₂.M (round K₁ S)) (through_crossmix τ₂ e₄' h2)
        (fun S hS => hS.2.2.2)
        (fun S S' _ _ e => round_injective hK₁ (sl2Step_inj _ (hK₂.det) e))
  · -- round 1's cross-mix sees a difference: Theorem G on round 1
    exact AtMost.of_inj (fun S => sl2Step K₁.M S) (through_crossmix τ₁ e₄ h1)
      (fun S hS => hS.2.1)
      (fun S S' _ _ e => sl2Step_inj _ (hK₁.det) e)

end MonsterHash.TheoremG
'''
open('../MonsterHash/TheoremG.lean', 'w').write(txt + TAIL)
print("K =", K, "lines:", len(txt.splitlines()))
