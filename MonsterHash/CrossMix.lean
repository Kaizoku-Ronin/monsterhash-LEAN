/-
Theorem F: Theorem C's twin along the y-axis does not survive the cross-mix.

The twin: Feistel input difference (0, α, 0, 0); fold 0 sees nothing; folds 1–3
(counting from 0) copy (0, α), (0, α), (0, 2α) on horizontal mirror lines
(Theorem B), so 2p states follow it through the Feistel step.  Its output
difference (0, 2α, 0, 3α) lands in b and d, the two words the cross-mix's own
fold reads.  By Theorem B that fold's first output difference is

    2·2α·(b − m) + (2α)² − 2·3α·(d − m) − (3α)² + 2α,

and b is the same for every pair of the family.  So fixing the cross-mix fold's
output difference fixes d.  Then d fixes fold 3's input up to the side of m it
lies on, and fold 3's line fixes fold 2's input up to its side: at most 4 states.

* `twin_bound` — any trail whose folds 1–3 sit on horizontal mirror lines and
  whose cross-mix fold sees a difference with a nonzero d-part: at most 4 states
  follow it through the Feistel step and the cross-mix's fold.
* `twin_round_bound` — so for every key with a sound linear part and every α ≠ 0,
  at most 4 states follow the twin through the cross-mix's fold with a given
  output difference.
  The 2p pairs of the twin spread over different output differences of the round.
* `two_round_cost` — every two-round trail costs at least 7 equations.  A round
  whose cross-mix sees a difference pays at least one more at the cross-mix's
  fold; two rounds that keep the XORs out of play pay it in the second round's
  Feistel step instead (Theorem D).
-/
import MonsterHash.RightPairs

namespace MonsterHash.CrossMix
open MonsterHash MonsterHash.Fold MonsterHash.Round MonsterHash.Shortcut MonsterHash.TwoRounds
  MonsterHash.RightPairs

set_option linter.unusedSectionVars false

variable {p : Nat} [NeZero p] [Modulus p]
local notation "F" => Fin p

/-! ## The cross-mix's own fold -/

/-- Output difference of the cross-mix's fold, which reads `(b, d)`. -/
def xmDiff (s s' : St p) : F × F :=
  ((bsFold s'.b s'.d).1 - (bsFold s.b s.d).1, (bsFold s'.b s'.d).2 - (bsFold s.b s.d).2)

/-- `U` follows the Feistel trail `τ`, and the cross-mix's fold then shows the
output difference `e₄`. -/
def FollowsXM (τ : Trail p) (e₄ : F × F) (U : St p) : Prop :=
  Follows τ U ∧ xmDiff (feistel4 U) (feistel4 (add U τ.Δ)) = e₄

theorem sol_xm (s D : St p) :
    Sol D.b D.d (xmDiff s (add s D)).1 (xmDiff s (add s D)).2 (s.b, s.d) := by
  unfold Sol xmDiff add
  exact ⟨rfl, rfl⟩

/-- The Feistel output's `b` is fold 3's `y`. -/
theorem feistel4_b (V : St p) :
    (feistel4 V).b = (fin (feistelRound (feistelRound (feistelRound V)))).2 := rfl

/-- The Feistel output's `d` is fold 2's `y` plus fold 3's second output coordinate. -/
theorem feistel4_d (V : St p) : (feistel4 V).d = (fin (feistelRound (feistelRound V))).2 +
    (bsFold (fin (feistelRound (feistelRound (feistelRound V)))).1
      (fin (feistelRound (feistelRound (feistelRound V)))).2).2 := rfl

/-- On a right pair, Theorem B's first equation for the cross-mix's fold, written
with the fold inputs of the Feistel step. -/
theorem xm_E1 {τ : Trail p} {e₄ : F × F} {V : St p} (h : FollowsXM τ e₄ V) :
    2 * τ.D₄.b * ctr (fin (feistelRound (feistelRound (feistelRound V)))).2 + τ.D₄.b * τ.D₄.b
      - 2 * τ.D₄.d * ctr ((fin (feistelRound (feistelRound V))).2 +
          (bsFold (fin (feistelRound (feistelRound (feistelRound V)))).1
            (fin (feistelRound (feistelRound (feistelRound V)))).2).2)
      - τ.D₄.d * τ.D₄.d + τ.D₄.b = e₄.1 := by
  obtain ⟨hf, hx⟩ := h
  obtain ⟨_, _, _, k4⟩ := hf.chain
  rw [k4] at hx
  have := sol_E1 (sol_xm (feistel4 V) τ.D₄)
  simp only at this
  rw [hx, feistel4_b, feistel4_d] at this
  exact this

/-- Fold 3's `y` is fold 1's `y` plus fold 2's second output coordinate. -/
theorem fin_fr3_snd (V : St p) : (fin (feistelRound (feistelRound (feistelRound V)))).2 =
    (fin (feistelRound V)).2 + (bsFold (fin (feistelRound (feistelRound V))).1
      (fin (feistelRound (feistelRound V))).2).2 := rfl

/-! ## The twin's family does not survive the cross-mix's fold -/

/-- **Theorem F.**  If folds 1–3 of a trail (counting from 0) sit on horizontal mirror lines and
the cross-mix's fold sees a difference whose `d`-part is nonzero, then for every
output difference `e₄` of that fold at most 4 states follow the trail through the
Feistel step and the cross-mix's fold.  The 4 come from the sides of `m` on which
the inputs of folds 2 and 3 lie. -/
theorem twin_bound (τ : Trail p) (e₄ : F × F) (h1 : HLine τ.D₁ τ.e₁) (h2 : HLine τ.D₂ τ.e₂)
    (h3 : HLine τ.D₃ τ.e₃) (hd : τ.D₄.d ≠ 0) : AtMost (FollowsXM τ e₄) 4 := by
  apply AtMost.pair (fun U => sgn (fin (feistelRound (feistelRound U))).1)
    (fun U => sgn (fin (feistelRound (feistelRound (feistelRound U)))).1) sgn_atMost sgn_atMost
    (fun U _ => ⟨sgn_cases _, sgn_cases _⟩)
  intro U U' hU hU' s2 s3
  have e := xm_E1 hU
  have e' := xm_E1 hU'
  obtain ⟨_, q1, q2, q3⟩ := hU.1.sols
  obtain ⟨_, q1', q2', q3'⟩ := hU'.1.sols
  have l1 := h1.line q1
  have l1' := h1.line q1'
  have l2 := h2.line q2
  have l2' := h2.line q2'
  have l3 := h3.line q3
  have l3' := h3.line q3'
  have c2 := ctr_ne_zero_of_root h2.2.1 l2
  have c3 := ctr_ne_zero_of_root h3.2.1 l3
  have r3 := fin_fr3_snd U
  have r3' := fin_fr3_snd U'
  have hk : 2 * τ.D₄.d ≠ 0 := by
    intro h0
    rcases (Modulus.good (p := p)).dom _ _ h0 with h | h
    · exact (Modulus.good (p := p)).two_ne_zero h
    · exact hd h
  apply fr2_inj
  apply fr_pair_inj
  all_goals
    generalize fin (feistelRound (feistelRound (feistelRound U))) = z3 at *
    generalize fin (feistelRound (feistelRound U)) = z2 at *
    generalize fin (feistelRound U) = z1 at *
    generalize fin (feistelRound (feistelRound (feistelRound U'))) = z3' at *
    generalize fin (feistelRound (feistelRound U')) = z2' at *
    generalize fin (feistelRound U') = z1' at *
    obtain ⟨x1, w1⟩ := z1
    obtain ⟨x2, w2⟩ := z2
    obtain ⟨x3, w3⟩ := z3
    obtain ⟨x1', w1'⟩ := z1'
    obtain ⟨x2', w2'⟩ := z2'
    obtain ⟨x3', w3'⟩ := z3'
    simp only at e e' l1 l1' l2 l2' l3 l3' c2 c3 r3 r3' s2 s3 ⊢
    -- the three horizontal lines: the same `y` for both states
    have y1 : w1 = w1' := (Modulus.good (p := p)).eq_of_two_mul (by grind)
    have y2 : w2 = w2' := (Modulus.good (p := p)).eq_of_two_mul (by grind)
    have y3 : w3 = w3' := (Modulus.good (p := p)).eq_of_two_mul (by grind)
    subst y1 y2 y3
    -- fold 3's line fixes fold 2's input, given its side of m
    have hx2 : x2 = x2' := fold_snd_side_inj c2 s2 (by grind)
    -- the cross-mix's fold fixes the Feistel output's d, hence fold 3's input
    have hctr : ctr (w2 + (bsFold x3 w3).2) = ctr (w2 + (bsFold x3' w3).2) := by
      have := (Modulus.good (p := p)).cancel hk
        (by grind : 2 * τ.D₄.d * (ctr (w2 + (bsFold x3 w3).2) - ctr (w2 + (bsFold x3' w3).2)) = 0)
      grind
    have hx3 : x3 = x3' := fold_snd_side_inj c3 s3 (by have := ctr_inj hctr; grind)
    subst hx2 hx3
    rfl

/-- Theorem C's twin along the y-axis, as a Feistel trail. -/
def twin (α : F) : Trail p := ⟨⟨0, α, 0, 0⟩, (0, 0), (0, α), (0, α), (0, 2 * α)⟩

/-- The twin's Feistel output difference is `(0, 2α, 0, 3α)`: it lands in `b` and `d`. -/
theorem twin_D₄ (α : F) : (twin α).D₄ = ⟨0, 2 * α, 0, 3 * α⟩ := by
  apply St.ext' <;> simp only [twin, Trail.D₄, Trail.D₃, Trail.D₂, Trail.D₁, next] <;> grind

/-- **Theorem F for the twin.**  For every key with a sound linear part, every
`α ≠ 0` and every
output difference `e₄` of the cross-mix's fold, at most 4 states `S` follow the
twin through the round's Feistel step and the cross-mix's fold.  (The pair is
`S` and the state whose SL(2) image differs from `S`'s by `(0, α, 0, 0)`; the
SL(2) step is a bijection, so this counts pairs of the round.) -/
theorem twin_round_bound (K : Key p) (hK : K.Lin) (α : F) (hα : α ≠ 0) (e₄ : F × F) :
    AtMost (fun S => FollowsXM (twin α) e₄ (sl2Step K.M S)) 4 := by
  have h2α : 2 * α ≠ 0 := by
    intro h0
    rcases (Modulus.good (p := p)).dom _ _ h0 with h | h
    · exact (Modulus.good (p := p)).two_ne_zero h
    · exact hα h
  have h3 : (3 : F) ≠ 0 := Modulus.three_ne_zero
  have h3α : 3 * α ≠ 0 := by
    intro h0
    rcases (Modulus.good (p := p)).dom _ _ h0 with h | h
    · exact h3 h
    · exact hα h
  have hb := twin_bound (twin α) e₄
      (by refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [twin, Trail.D₁, next] <;> grind)
      (by refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [twin, Trail.D₂, Trail.D₁, next] <;> grind)
      (by refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [twin, Trail.D₃, Trail.D₂, Trail.D₁, next] <;> grind)
      (by rw [twin_D₄]; exact h3α)
  exact AtMost.of_inj (fun S => sl2Step K.M S) hb (fun _ h => h)
    (fun S S' _ _ e => sl2Step_inj _ (hK.det) e)

/-! ## Every two-round trail costs at least seven equations -/

/-- The cross-mix's fold copies the difference it sees. -/
def xmCopies (s s' : St p) : Prop :=
  (bsFold s'.b s'.d).1 - (bsFold s.b s.d).1 = s'.b - s.b ∧
  (bsFold s'.b s'.d).2 - (bsFold s.b s.d).2 = s'.d - s.d

instance (s s' : St p) : Decidable (xmCopies s s') := by unfold xmCopies; infer_instance
instance (s s' : St p) : Decidable (xorFree s s') := by unfold xorFree; infer_instance

/-- Equations the cross-mix's fold imposes: 0 if it sees no difference (the round
keeps the XORs out of play), 1 if it copies the difference, 2 otherwise. -/
def xmCost (s s' : St p) : Nat := if xorFree s s' then 0 else if xmCopies s s' then 1 else 2

/-- Equations one round imposes: its four Feistel folds and the cross-mix's fold. -/
def roundCost (U U' : St p) : Nat :=
  foldCost U U' + foldCost (feistelRound U) (feistelRound U') +
  foldCost (feistelRound (feistelRound U)) (feistelRound (feistelRound U')) +
  foldCost (feistelRound (feistelRound (feistelRound U)))
    (feistelRound (feistelRound (feistelRound U'))) +
  xmCost (feistel4 U) (feistel4 U')

theorem foldCost_ge (s s' : St p) : 2 * (if copies s s' then 0 else 1) ≤ foldCost s s' := by
  by_cases hc : copies s s'
  · simp [hc]
  · have hs : ¬same s s' := fun h => hc (copies_of_same h)
    rw [foldCost_two hs hc]
    simp [hc]

theorem xmCost_pos {s s' : St p} (h : ¬xorFree s s') : 1 ≤ xmCost s s' := by
  unfold xmCost
  simp only [h, ↓reduceIte]
  split <;> omega

/-- **Every two-round trail costs at least 7 equations** in the 4 unknowns of a
freely chosen state, whatever happens in the XORs, for any valid first key and any
second key with a sound linear part. -/
theorem two_round_cost (K₁ K₂ : Key p) (hK₁ : K₁.Valid) (hK₂ : K₂.Lin) (S S' : St p)
    (hne : S ≠ S') :
    7 ≤ roundCost (sl2Step K₁.M S) (sl2Step K₁.M S') +
      roundCost (sl2Step K₂.M (round K₁ S)) (sl2Step K₂.M (round K₁ S')) := by
  have hne1 : sl2Step K₁.M S ≠ sl2Step K₁.M S' :=
    fun h => hne (sl2Step_inj _ (hK₁.det) h)
  have hne2 : sl2Step K₂.M (round K₁ S) ≠ sl2Step K₂.M (round K₁ S') :=
    fun h => hne (round_injective hK₁ (sl2Step_inj _ (hK₂.det) h))
  have c1 := round_cost _ _ hne1
  have c2 := round_cost _ _ hne2
  unfold roundCost
  by_cases x1 : xorFree (feistel4 (sl2Step K₁.M S)) (feistel4 (sl2Step K₁.M S'))
  · by_cases x2 : xorFree (feistel4 (sl2Step K₂.M (round K₁ S)))
        (feistel4 (sl2Step K₂.M (round K₁ S')))
    · -- both rounds keep the XORs out of play: Theorem D, two folds that don't copy
      have nc := two_rounds_noncopies K₁ K₂ hK₁.toLin hK₂ S S' hne x1 x2
      unfold nonCopies at nc
      have g0 := foldCost_ge (sl2Step K₂.M (round K₁ S)) (sl2Step K₂.M (round K₁ S'))
      have g1 := foldCost_ge (feistelRound (sl2Step K₂.M (round K₁ S)))
        (feistelRound (sl2Step K₂.M (round K₁ S')))
      have g2 := foldCost_ge (feistelRound (feistelRound (sl2Step K₂.M (round K₁ S))))
        (feistelRound (feistelRound (sl2Step K₂.M (round K₁ S'))))
      have g3 := foldCost_ge (feistelRound (feistelRound (feistelRound (sl2Step K₂.M (round K₁ S)))))
        (feistelRound (feistelRound (feistelRound (sl2Step K₂.M (round K₁ S')))))
      omega
    · have := xmCost_pos x2
      omega
  · have := xmCost_pos x1
    omega

end MonsterHash.CrossMix
