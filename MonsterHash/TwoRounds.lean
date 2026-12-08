/-
Theorem D: two rounds.

Theorem C pushes a difference through one full round for free because every
fold in the Feistel step *copies* the difference it is given (mirror lines,
Theorem B) and the cross-mix never sees a difference in `b` or `d`, so its
XORs and its fold get identical inputs on both sides ("XOR-free").

Here:

* `round_cost` — every Feistel step whose two inputs differ costs at least
  3 equations over 𝔽_p, counting 0 for a fold that sees no difference, 1 for a
  fold that copies its difference (at best a mirror line, Theorem B) and 2 for
  any other active fold (at most 6 points, Theorem B).  Nothing is assumed about
  the cross-mix: this holds for every trail, whatever happens in the XORs.

* The SL(2) matrix's top-right entry is nonzero (part of `Key.Lin`; for v0.8's
  matrices this holds once p > 2^16, `Round.action_m01_ne_zero`).  So an x-aligned
  difference (Δa, 0, Δc, 0) leaving one round always enters the next round's
  Feistel step with nonzero y-parts.

* `two_rounds_noncopies` — if two consecutive rounds are both XOR-free, then at
  least two of the second round's four folds change the difference they see.
  So the trail of Theorem C cannot be continued through a second round by any
  trail that keeps the XORs out of play (`no_two_round_copy_trail`).  Proved for
  every pair of keys with `Key.Lin`: nothing is assumed about the XOR steps, so
  the round as shipped is covered too.

Together: one round costs ≥ 3 equations in the 4 unknowns of a freely chosen
state, two rounds ≥ 6 (≥ 7 if the XORs are kept out of play).
-/
import MonsterHash.Shortcut

namespace MonsterHash.TwoRounds
open MonsterHash MonsterHash.Fold MonsterHash.Round MonsterHash.Shortcut

set_option linter.unusedSectionVars false

variable {p : Nat} [NeZero p] [Modulus p]
local notation "F" => Fin p

/-! ## Vocabulary -/

/-- The fold inside `feistelRound s` sees `(s.c, s.d)`.  It *copies* the pair's
difference if its output difference equals its input difference. -/
def copies (s s' : St p) : Prop :=
  (bsFold s'.c s'.d).1 - (bsFold s.c s.d).1 = s'.c - s.c ∧
  (bsFold s'.c s'.d).2 - (bsFold s.c s.d).2 = s'.d - s.d

instance (s s' : St p) : Decidable (copies s s') := by unfold copies; infer_instance

/-- The fold inside `feistelRound s` sees no difference. -/
def same (s s' : St p) : Prop := s.c = s'.c ∧ s.d = s'.d

instance (s s' : St p) : Decidable (same s s') := by unfold same; infer_instance

/-- The cross-mix sees no difference in `b` or `d`. -/
def xorFree (s s' : St p) : Prop := s.b = s'.b ∧ s.d = s'.d

/-- Equations a fold call imposes on its input, at least: 0, 1 (copy) or 2. -/
def foldCost (s s' : St p) : Nat :=
  if same s s' then 0 else if copies s s' then 1 else 2

/-- Number of folds, among the four in a Feistel step, that do not copy. -/
def nonCopies (U U' : St p) : Nat :=
  (if copies U U' then 0 else 1) +
  (if copies (feistelRound U) (feistelRound U') then 0 else 1) +
  (if copies (feistelRound (feistelRound U)) (feistelRound (feistelRound U')) then 0 else 1) +
  (if copies (feistelRound (feistelRound (feistelRound U)))
      (feistelRound (feistelRound (feistelRound U'))) then 0 else 1)

theorem copies_of_same {s s' : St p} (h : same s s') : copies s s' := by
  obtain ⟨h1, h2⟩ := h
  unfold copies
  rw [h1, h2]
  constructor <;> grind

theorem feistelRound_inj {s s' : St p} (h : feistelRound s = feistelRound s') : s = s' := by
  rw [← feistelRound_left_inv s, ← feistelRound_left_inv s', h]

theorem eq_of_two_same {s s' : St p} (h0 : same s s') (h1 : same (feistelRound s) (feistelRound s')) :
    s = s' := by
  obtain ⟨hc, hd⟩ := h0
  obtain ⟨hc1, hd1⟩ := h1
  simp only [feistelRound] at hc1 hd1
  rw [hc, hd] at hc1 hd1
  apply St.ext' <;> grind

/-- Inactive, then a copy, then inactive is impossible. -/
theorem same_copy_same {s s' : St p} (h0 : same s s')
    (h2 : same (feistelRound (feistelRound s)) (feistelRound (feistelRound s')))
    (hc : copies (feistelRound s) (feistelRound s')) : same (feistelRound s) (feistelRound s') := by
  obtain ⟨h0c, h0d⟩ := h0
  obtain ⟨h2c, h2d⟩ := h2
  obtain ⟨hcx, hcy⟩ := hc
  simp only [feistelRound] at h2c h2d hcx hcy ⊢
  constructor <;> grind

/-- Inactive, copy, copy, inactive is impossible (it would need 2δ = 0). -/
theorem same_copy_copy_same {s s' : St p} (h0 : same s s')
    (h3 : same (feistelRound (feistelRound (feistelRound s)))
      (feistelRound (feistelRound (feistelRound s'))))
    (hc1 : copies (feistelRound s) (feistelRound s'))
    (hc2 : copies (feistelRound (feistelRound s)) (feistelRound (feistelRound s'))) :
    same (feistelRound s) (feistelRound s') := by
  obtain ⟨h0c, h0d⟩ := h0
  obtain ⟨h3c, h3d⟩ := h3
  obtain ⟨hcx1, hcy1⟩ := hc1
  obtain ⟨hcx2, hcy2⟩ := hc2
  simp only [feistelRound] at h3c h3d hcx1 hcy1 hcx2 hcy2 ⊢
  have e1 : 2 * ((feistelRound s').c - (feistelRound s).c) = 0 := by
    simp only [feistelRound]; grind
  have e2 : 2 * ((feistelRound s').d - (feistelRound s).d) = 0 := by
    simp only [feistelRound]; grind
  have f1 := (Modulus.good (p := p)).cancel (Modulus.good (p := p)).two_ne_zero e1
  have f2 := (Modulus.good (p := p)).cancel (Modulus.good (p := p)).two_ne_zero e2
  simp only [feistelRound] at f1 f2
  constructor <;> grind

/-! ## Every round costs at least three equations -/

theorem foldCost_same {s s' : St p} (h : same s s') : foldCost s s' = 0 := by
  simp [foldCost, h]

theorem foldCost_pos {s s' : St p} (h : ¬same s s') : 1 ≤ foldCost s s' := by
  unfold foldCost; simp only [h, ↓reduceIte]; split <;> omega

theorem foldCost_two {s s' : St p} (h : ¬same s s') (hc : ¬copies s s') : foldCost s s' = 2 := by
  simp [foldCost, h, hc]

/-- **Per-round cost.** If the inputs of a Feistel step differ, its four folds
impose at least three equations over 𝔽_p in total. -/
theorem round_cost (T T' : St p) (hne : T ≠ T') :
    3 ≤ foldCost T T' + foldCost (feistelRound T) (feistelRound T')
      + foldCost (feistelRound (feistelRound T)) (feistelRound (feistelRound T'))
      + foldCost (feistelRound (feistelRound (feistelRound T)))
          (feistelRound (feistelRound (feistelRound T'))) := by
  -- two consecutive folds that see no difference force T = T'
  have n12 : ¬(same T T' ∧ same (feistelRound T) (feistelRound T')) :=
    fun ⟨a, b⟩ => hne (eq_of_two_same a b)
  have n23 : ¬(same (feistelRound T) (feistelRound T') ∧
      same (feistelRound (feistelRound T)) (feistelRound (feistelRound T'))) :=
    fun ⟨a, b⟩ => hne (feistelRound_inj (eq_of_two_same a b))
  have n34 : ¬(same (feistelRound (feistelRound T)) (feistelRound (feistelRound T')) ∧
      same (feistelRound (feistelRound (feistelRound T)))
        (feistelRound (feistelRound (feistelRound T')))) :=
    fun ⟨a, b⟩ => hne (feistelRound_inj (feistelRound_inj (eq_of_two_same a b)))
  by_cases z1 : same T T'
  · have nz2 : ¬same (feistelRound T) (feistelRound T') := fun h => n12 ⟨z1, h⟩
    rw [foldCost_same z1]
    have p2 := foldCost_pos nz2
    by_cases z3 : same (feistelRound (feistelRound T)) (feistelRound (feistelRound T'))
    · -- z1, z3 inactive: fold 2 cannot copy
      have nz4 : ¬same (feistelRound (feistelRound (feistelRound T)))
          (feistelRound (feistelRound (feistelRound T'))) := fun h => n34 ⟨z3, h⟩
      rw [foldCost_same z3]
      have p4 := foldCost_pos nz4
      by_cases c2 : copies (feistelRound T) (feistelRound T')
      · exact absurd (same_copy_same z1 z3 c2) nz2
      · rw [foldCost_two nz2 c2]; omega
    · have p3 := foldCost_pos z3
      by_cases z4 : same (feistelRound (feistelRound (feistelRound T)))
          (feistelRound (feistelRound (feistelRound T')))
      · -- z1, z4 inactive: folds 2 and 3 cannot both copy
        rw [foldCost_same z4]
        by_cases c2 : copies (feistelRound T) (feistelRound T')
        · by_cases c3 : copies (feistelRound (feistelRound T)) (feistelRound (feistelRound T'))
          · exact absurd (same_copy_copy_same z1 z4 c2 c3) nz2
          · rw [foldCost_two z3 c3]; omega
        · rw [foldCost_two nz2 c2]; omega
      · have p4 := foldCost_pos z4
        omega
  · have p1 := foldCost_pos z1
    by_cases z2 : same (feistelRound T) (feistelRound T')
    · have nz3 : ¬same (feistelRound (feistelRound T)) (feistelRound (feistelRound T')) :=
        fun h => n23 ⟨z2, h⟩
      rw [foldCost_same z2]
      have p3 := foldCost_pos nz3
      by_cases z4 : same (feistelRound (feistelRound (feistelRound T)))
          (feistelRound (feistelRound (feistelRound T')))
      · -- z2, z4 inactive: fold 3 cannot copy
        rw [foldCost_same z4]
        by_cases c3 : copies (feistelRound (feistelRound T)) (feistelRound (feistelRound T'))
        · exact absurd (same_copy_same z2 z4 c3) nz3
        · rw [foldCost_two nz3 c3]; omega
      · have p4 := foldCost_pos z4
        omega
    · have p2 := foldCost_pos z2
      by_cases z3 : same (feistelRound (feistelRound T)) (feistelRound (feistelRound T'))
      · have nz4 : ¬same (feistelRound (feistelRound (feistelRound T)))
            (feistelRound (feistelRound (feistelRound T'))) := fun h => n34 ⟨z3, h⟩
        have p4 := foldCost_pos nz4
        omega
      · have p3 := foldCost_pos z3
        omega

/-! ## Two rounds -/

/-- The SL(2) step on an x-aligned difference. -/
theorem sl2Step_dx (M : Mat p) (R : St p) (A C : F) :
    sl2Step M (dx R A C) = add (sl2Step M R) ⟨A * M.m00, A * M.m01, C * M.m00, C * M.m01⟩ := by
  apply St.ext' <;> simp only [sl2Step, dx, add] <;> grind

theorem dx_of_xorFree {T T' : St p} (h : xorFree T T') : T' = dx T (T'.a - T.a) (T'.c - T.c) := by
  obtain ⟨hb, hd⟩ := h
  apply St.ext' <;> simp only [dx] <;> grind

/-- The core: a Feistel step whose input difference is `(A·v, C·v)` with `v` the
SL(2) row, whose output is XOR-free and in which at most one fold fails to copy,
must have `A = C = 0`. -/
theorem feistel_core (U U' : St p) (A C : F) (M : Mat p) (hm : M.m01 ≠ 0)
    (hU : U' = add U ⟨A * M.m00, A * M.m01, C * M.m00, C * M.m01⟩)
    (hx : xorFree (feistel4 U) (feistel4 U'))
    (hcount : nonCopies U U' ≤ 1) : A = 0 ∧ C = 0 := by
  unfold feistel4 at hx
  unfold nonCopies at hcount
  obtain ⟨hxb, hxd⟩ := hx
  have ha : U'.a = U.a + A * M.m00 := by rw [hU]; rfl
  have hb : U'.b = U.b + A * M.m01 := by rw [hU]; rfl
  have hc : U'.c = U.c + C * M.m00 := by rw [hU]; rfl
  have hd : U'.d = U.d + C * M.m01 := by rw [hU]; rfl
  -- the copy fact for a fold that sees no difference
  have sc : ∀ s s' : St p, s.c = s'.c → s.d = s'.d → copies s s' :=
    fun s s' h1 h2 => copies_of_same ⟨h1, h2⟩
  -- the all-copy case gives (2A+3C)·m01 = 0 and (3A+5C)·m01 = 0
  have finish : (2 * A + 3 * C) * M.m01 = 0 → (3 * A + 5 * C) * M.m01 = 0 → A = 0 ∧ C = 0 := by
    intro e4 e5
    have f4 := (Modulus.good (p := p)).cancel hm (by grind : M.m01 * (2 * A + 3 * C) = 0)
    have f5 := (Modulus.good (p := p)).cancel hm (by grind : M.m01 * (3 * A + 5 * C) = 0)
    -- the system has determinant 1, so integer combinations solve it
    have hA : A = 5 * (2 * A + 3 * C) - 3 * (3 * A + 5 * C) := by grind
    have hC : C = 2 * (3 * A + 5 * C) - 3 * (2 * A + 3 * C) := by grind
    rw [f4, f5] at hA hC
    constructor <;> grind
  by_cases c1 : copies U U' <;>
  by_cases c2 : copies (feistelRound U) (feistelRound U') <;>
  by_cases c3 : copies (feistelRound (feistelRound U)) (feistelRound (feistelRound U')) <;>
  by_cases c4 : copies (feistelRound (feistelRound (feistelRound U)))
      (feistelRound (feistelRound (feistelRound U')))
  all_goals simp only [c1, c2, c3, c4, ↓reduceIte] at hcount
  all_goals first | omega | skip
  -- all four copy
  · obtain ⟨c1x, c1y⟩ := c1
    obtain ⟨c2x, c2y⟩ := c2
    obtain ⟨c3x, c3y⟩ := c3
    obtain ⟨c4x, c4y⟩ := c4
    simp only [feistelRound] at c1x c1y c2x c2y c3x c3y c4x c4y hxb hxd
    exact finish (by grind) (by grind)
  -- only fold 4 fails: then fold 4 sees no difference, so it copies
  · exfalso; apply c4
    obtain ⟨c1x, c1y⟩ := c1
    obtain ⟨c2x, c2y⟩ := c2
    obtain ⟨c3x, c3y⟩ := c3
    simp only [feistelRound] at c1x c1y c2x c2y c3x c3y hxb
    have e : (2 * A + 3 * C) * M.m01 = 0 := by grind
    have f := (Modulus.good (p := p)).cancel hm (by grind : M.m01 * (2 * A + 3 * C) = 0)
    apply sc <;> simp only [feistelRound] <;> grind
  -- only fold 3 fails
  · exfalso; apply c3
    obtain ⟨c1x, c1y⟩ := c1
    obtain ⟨c2x, c2y⟩ := c2
    obtain ⟨c4x, c4y⟩ := c4
    simp only [feistelRound] at c1x c1y c2x c2y c4x c4y hxb hxd
    have e : (A + 2 * C) * M.m01 = 0 := by grind
    have f := (Modulus.good (p := p)).cancel hm (by grind : M.m01 * (A + 2 * C) = 0)
    apply sc <;> simp only [feistelRound] <;> grind
  -- only fold 2 fails
  · exfalso; apply c2
    obtain ⟨c1x, c1y⟩ := c1
    obtain ⟨c3x, c3y⟩ := c3
    obtain ⟨c4x, c4y⟩ := c4
    simp only [feistelRound] at c1x c1y c3x c3y c4x c4y hxb hxd
    have e : (A + C) * M.m01 = 0 := by grind
    have f := (Modulus.good (p := p)).cancel hm (by grind : M.m01 * (A + C) = 0)
    apply sc <;> simp only [feistelRound] <;> grind
  -- only fold 1 fails
  · exfalso; apply c1
    obtain ⟨c2x, c2y⟩ := c2
    obtain ⟨c3x, c3y⟩ := c3
    obtain ⟨c4x, c4y⟩ := c4
    simp only [feistelRound] at c2x c2y c3x c3y c4x c4y hxb hxd
    have e : C * M.m01 = 0 := by grind
    have f := (Modulus.good (p := p)).cancel hm (by grind : M.m01 * C = 0)
    apply sc <;> grind

/-- **Theorem D.** For any two keys with sound linear parts and any two distinct
states: if both rounds are XOR-free, then at least two of the four folds in the
second round's Feistel step change the difference they are given.  The XOR steps
are arbitrary, so this covers the round as shipped too. -/
theorem two_rounds_noncopies (K₁ K₂ : Key p) (hK₁ : K₁.Lin) (hK₂ : K₂.Lin) (S S' : St p)
    (hne : S ≠ S')
    (h1 : xorFree (feistel4 (sl2Step K₁.M S)) (feistel4 (sl2Step K₁.M S')))
    (h2 : xorFree (feistel4 (sl2Step K₂.M (round K₁ S)))
      (feistel4 (sl2Step K₂.M (round K₁ S')))) :
    2 ≤ nonCopies (sl2Step K₂.M (round K₁ S)) (sl2Step K₂.M (round K₁ S')) := by
  apply Classical.byContradiction
  intro hlt
  have hle : nonCopies (sl2Step K₂.M (round K₁ S))
      (sl2Step K₂.M (round K₁ S')) ≤ 1 := by omega
  -- round 1 leaves an x-aligned difference (A, 0, C, 0)
  have hT := dx_of_xorFree h1
  generalize hea : (feistel4 (sl2Step K₁.M S')).a - (feistel4 (sl2Step K₁.M S)).a = ea
    at hT
  generalize hec : (feistel4 (sl2Step K₁.M S')).c - (feistel4 (sl2Step K₁.M S)).c = ec
    at hT
  have hR : round K₁ S' = dx (round K₁ S) ((ea + ec * 196883) * K₁.ra)
      (ec + (ea + ec * 196883) * 143) := by
    unfold round; rw [hT, crossMix_dx, rotStep_dx]
  -- round 2 sees (A·v, C·v), v = top row of the SL(2) matrix
  have hU := sl2Step_dx K₂.M (round K₁ S) ((ea + ec * 196883) * K₁.ra)
    (ec + (ea + ec * 196883) * 143)
  rw [← hR] at hU
  obtain ⟨hA, hC⟩ := feistel_core _ _ _ _ _ (hK₂.m01) hU h2 hle
  -- so the round-1 Feistel outputs agree, hence the inputs, hence S = S'
  have h2s := hK₁.ra_ne_zero
  have hA' : (ea + ec * 196883) = 0 := by
    have := (Modulus.good (p := p)).cancel h2s (by grind : K₁.ra * (ea + ec * 196883) = 0)
    exact this
  have hec0 : ec = 0 := by grind
  have hea0 : ea = 0 := by grind
  rw [hea0, hec0] at hT
  have hT0 : feistel4 (sl2Step K₁.M S') = feistel4 (sl2Step K₁.M S) := by
    rw [hT]; apply St.ext' <;> simp only [dx] <;> grind
  have hT1 := congrArg feistel4Inv hT0
  rw [feistel4_left_inv, feistel4_left_inv] at hT1
  have hT2 := congrArg (sl2Step K₁.M.adj) hT1
  rw [sl2_left_inv _ (hK₁.det), sl2_left_inv _ (hK₁.det)] at hT2
  exact hne hT2.symm

/-- **Corollary.** No pair of distinct states follows a trail of Theorem C's kind
— every fold copies, the cross-mix sees no `b`/`d` difference — through two
consecutive rounds, for any keys with sound linear parts. -/
theorem no_two_round_copy_trail (K₁ K₂ : Key p) (hK₁ : K₁.Lin) (hK₂ : K₂.Lin) (S S' : St p)
    (hne : S ≠ S')
    (h1 : xorFree (feistel4 (sl2Step K₁.M S)) (feistel4 (sl2Step K₁.M S')))
    (h2 : xorFree (feistel4 (sl2Step K₂.M (round K₁ S)))
      (feistel4 (sl2Step K₂.M (round K₁ S'))))
    (hcopy : nonCopies (sl2Step K₂.M (round K₁ S))
      (sl2Step K₂.M (round K₁ S')) = 0) : False := by
  have := two_rounds_noncopies K₁ K₂ hK₁ hK₂ S S' hne h1 h2
  omega

end MonsterHash.TwoRounds
