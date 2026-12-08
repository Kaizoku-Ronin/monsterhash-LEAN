/-
Theorem I: every nonzero linear trail activates at least two folds per round.

Linear cryptanalysis over 𝔽ₚ follows a linear approximation through the round as a
*trail*: a mask (a vector over 𝔽ₚ) on every word at every stage.  Linear steps move
masks deterministically; at each nonlinear box (a fold, or one of the cross-mix's two
XOR steps) the trail chooses an input mask.  A trail's correlation is the product of
the boxes' correlations, and only transitions obeying these rules have nonzero
correlation, so they are the definition of a trail here:

* A box whose output mask is 0 has input mask 0 (orthogonality of additive characters).
* An XOR step `b' = g(b, ·)` that permutes its main input `b` (the repaired XOR,
  Theorem A) cannot send a nonzero output mask to an input mask that ignores `b`: for
  each value of the other input, the sum over `b` vanishes.
* A fold may send a nonzero output mask to the zero input mask.  The fold is not a
  bijection: for output masks `(w₁, 0)` the correlation with the zero input mask has
  size exactly `1/p` (`LinearFold.lean`).

A fold is *active* when its output mask is nonzero.  Each active fold multiplies the
trail's correlation by at most `max |C_F|`, measured at a few times `1/p`.

* `feistel_two_active`: a trail through the 4-round Feistel step with a nonzero output
  mask has at least 2 active folds and a nonzero input mask.  The bound is tight:
  folds 1 and 3, 2 and 4, or 2 and 3 can be the only active ones.
* `xm_nonzero`: the cross-mix sends a nonzero output mask to a nonzero input mask.
* `round_two_active`: the same for a whole round (SL(2) step, Feistel step, cross-mix,
  rotation), for every round key whose linear steps are invertible.
* `chain_active` (**Theorem I**): an r-round trail with a nonzero output mask activates
  at least 2r Feistel folds.

These statements are combinatorial: they count active folds and say nothing about how
small each fold's correlation is.  That bound needs exponential sums (`LinearFold.lean`
proves it exactly for the masks that read only the fold's first word).
-/
import MonsterHash.Fold

namespace MonsterHash.LinearTrails

variable {p : Nat} [NeZero p]

/-- A mask on two words: a fold's input or output, or one half of the Feistel state. -/
abbrev Mask2 (p : Nat) := Fin p × Fin p

/-- Componentwise sum of masks. -/
def add2 (x y : Mask2 p) : Mask2 p := (x.1 + y.1, x.2 + y.2)

theorem add2_zero (x : Mask2 p) : add2 x (0, 0) = x := by
  unfold add2; apply Prod.ext <;> simp

/-- 1 if the mask is nonzero, 0 if it is zero. -/
def nz (x : Mask2 p) : Nat := if x = (0, 0) then 0 else 1

theorem nz_of_ne {x : Mask2 p} (h : x ≠ (0, 0)) : nz x = 1 := by
  unfold nz; simp [h]

/-! ## The Feistel step -/

/-- A linear trail through the 4-round Feistel step, read from the output side.
The step computes `z₂ = z₀ + F(z₁)`, `z₃ = z₁ + F(z₂)`, `z₄ = z₂ + F(z₃)`,
`z₅ = z₃ + F(z₄)`, from input `(z₀, z₁)` to output `(z₄, z₅)`; fold `k` reads `zₖ`.
`t4`, `t5` are the output masks on `z₄`, `z₅`, and `gk` is the input mask the trail
chooses at fold `k`. -/
structure FTrail (p : Nat) where
  t4 : Mask2 p
  t5 : Mask2 p
  g1 : Mask2 p
  g2 : Mask2 p
  g3 : Mask2 p
  g4 : Mask2 p

namespace FTrail
variable (T : FTrail p)

/-- Output masks of folds 4, 3, 2, 1, found by peeling the rounds off from the output:
`⟨t, z₅⟩ = ⟨t, z₃⟩ + ⟨t, F(z₄)⟩ ≈ ⟨t, z₃⟩ + ⟨g₄, z₄⟩`, and so on. -/
def o4 : Mask2 p := T.t5
def o3 : Mask2 p := add2 T.t4 T.g4
def o2 : Mask2 p := add2 T.t5 T.g3
def o1 : Mask2 p := add2 (add2 T.t4 T.g4) T.g2

/-- The trail's input masks on `z₀` and `z₁`. -/
def in0 : Mask2 p := T.o1
def in1 : Mask2 p := add2 T.o2 T.g1

/-- A fold whose output mask is zero has input mask zero. -/
def Valid : Prop :=
  (T.o1 = (0, 0) → T.g1 = (0, 0)) ∧ (T.o2 = (0, 0) → T.g2 = (0, 0)) ∧
  (T.o3 = (0, 0) → T.g3 = (0, 0)) ∧ (T.o4 = (0, 0) → T.g4 = (0, 0))

/-- The number of active folds. -/
def active : Nat := nz T.o1 + nz T.o2 + nz T.o3 + nz T.o4

end FTrail

/-- **A Feistel trail with a nonzero output mask has at least two active folds and a
nonzero input mask.** -/
theorem feistel_two_active (T : FTrail p) (hv : T.Valid)
    (hout : ¬(T.t4 = (0, 0) ∧ T.t5 = (0, 0))) :
    2 ≤ T.active ∧ ¬(T.in0 = (0, 0) ∧ T.in1 = (0, 0)) := by
  obtain ⟨h1, h2, h3, h4⟩ := hv
  have e4 : T.o4 = T.t5 := rfl
  have e3 : T.o3 = add2 T.t4 T.g4 := rfl
  have e2 : T.o2 = add2 T.t5 T.g3 := rfl
  have e1 : T.o1 = add2 T.o3 T.g2 := rfl
  -- if fold 4 is active, so is one of folds 1–3
  have K1 : T.o4 ≠ (0, 0) → ¬(T.o1 = (0, 0) ∧ T.o2 = (0, 0) ∧ T.o3 = (0, 0)) := by
    rintro h4n ⟨_, z2, z3⟩
    apply h4n
    rw [e4, ← z2, e2, h3 z3, add2_zero]
  -- if fold 4 is inactive, fold 3 is active, and so is fold 1 or fold 2
  have K2 : T.o4 = (0, 0) → T.o3 ≠ (0, 0) ∧ ¬(T.o1 = (0, 0) ∧ T.o2 = (0, 0)) := by
    intro z4
    have ht5 : T.t5 = (0, 0) := by rw [← e4]; exact z4
    have ht4 : T.t4 ≠ (0, 0) := fun h => hout ⟨h, ht5⟩
    have h3' : T.o3 = T.t4 := by rw [e3, h4 z4, add2_zero]
    refine ⟨by rw [h3']; exact ht4, ?_⟩
    rintro ⟨z1, z2⟩
    apply ht4
    have e13 : T.o1 = T.o3 := by rw [e1, h2 z2, add2_zero]
    rw [← h3', ← e13]
    exact z1
  refine ⟨?_, ?_⟩
  · unfold FTrail.active
    by_cases z4 : T.o4 = (0, 0)
    · obtain ⟨n3, n12⟩ := K2 z4
      have a3 := nz_of_ne n3
      by_cases z1 : T.o1 = (0, 0)
      · have n2 : T.o2 ≠ (0, 0) := fun h => n12 ⟨z1, h⟩
        have a2 := nz_of_ne n2
        omega
      · have a1 := nz_of_ne z1
        omega
    · have a4 := nz_of_ne z4
      have k := K1 z4
      by_cases z1 : T.o1 = (0, 0)
      · by_cases z2 : T.o2 = (0, 0)
        · have n3 : T.o3 ≠ (0, 0) := fun h => k ⟨z1, z2, h⟩
          have a3 := nz_of_ne n3
          omega
        · have a2 := nz_of_ne z2
          omega
      · have a1 := nz_of_ne z1
        omega
  · -- a zero input mask forces every mask to zero
    rintro ⟨z0, z1⟩
    have zo1 : T.o1 = (0, 0) := z0
    have zg1 := h1 zo1
    have zo2 : T.o2 = (0, 0) := by
      have : T.in1 = add2 T.o2 T.g1 := rfl
      rw [this, zg1, add2_zero] at z1; exact z1
    have zg2 := h2 zo2
    have zo3 : T.o3 = (0, 0) := by rw [e1, zg2, add2_zero] at zo1; exact zo1
    have zg3 := h3 zo3
    have zt5 : T.t5 = (0, 0) := by rw [e2, zg3, add2_zero] at zo2; exact zo2
    have zg4 := h4 (by rw [e4]; exact zt5)
    have zt4 : T.t4 = (0, 0) := by rw [e3, zg4, add2_zero] at zo3; exact zo3
    exact hout ⟨zt4, zt5⟩

/-! ## The cross-mix -/

/-- A linear trail through the cross-mix, read from the output side.  Forward, the
cross-mix computes `(e₁, e₂) = F(b, d)`, `a' = a + K₁c + e₁`, `b' = g(b, K₃d)`,
`c' = c + K₂a' + e₂`, `d' = g(d, K₄b')`, where `g` is the repaired XOR step.
`α β γ δ` are the output masks on `a' b' c' d'`; `κd, κb` are the input masks chosen at
the step making `d'` (on `d` and `b'`), `νb, νd` at the step making `b'` (on `b` and
`d`), and `φb, φd` at the fold (on `b` and `d`). -/
structure XTrail (p : Nat) where
  α : Fin p
  β : Fin p
  γ : Fin p
  δ : Fin p
  κd : Fin p
  κb : Fin p
  νb : Fin p
  νd : Fin p
  φb : Fin p
  φd : Fin p

namespace XTrail
variable (K₁ K₂ : Fin p) (X : XTrail p)

/-- The transitions with nonzero correlation.  The fold's output mask is
`(α + K₂γ, γ)`: the mask on `a'`, plus what `c'` passes back through `K₂a'`, and the
mask on `c'`. -/
def Valid : Prop :=
  (X.δ = 0 → X.κd = 0 ∧ X.κb = 0) ∧ (X.δ ≠ 0 → X.κd ≠ 0) ∧
  (X.β + X.κb = 0 → X.νb = 0 ∧ X.νd = 0) ∧ (X.β + X.κb ≠ 0 → X.νb ≠ 0) ∧
  (X.α + K₂ * X.γ = 0 → X.γ = 0 → X.φb = 0 ∧ X.φd = 0)

/-- The input masks on `a, b, c, d`: the Feistel step's output words. -/
def ia : Fin p := X.α + K₂ * X.γ
def ib : Fin p := X.νb + X.φb
def ic : Fin p := X.γ + K₁ * (X.α + K₂ * X.γ)
def idd : Fin p := X.κd + X.νd + X.φd

end XTrail

/-- **The cross-mix sends a nonzero output mask to a nonzero input mask**, for any
constants `K₁, K₂`. -/
theorem xm_nonzero (K₁ K₂ : Fin p) (X : XTrail p) (hv : X.Valid K₂)
    (hout : ¬(X.α = 0 ∧ X.β = 0 ∧ X.γ = 0 ∧ X.δ = 0)) :
    ¬(X.ia K₂ = 0 ∧ X.ib = 0 ∧ X.ic K₁ K₂ = 0 ∧ X.idd = 0) := by
  obtain ⟨hd0, hd1, hb0, hb1, hf⟩ := hv
  rintro ⟨ha, hb, hc, hd⟩
  simp only [XTrail.ia, XTrail.ib, XTrail.ic, XTrail.idd] at ha hb hc hd
  have hγ : X.γ = 0 := by rw [ha] at hc; grind
  have hα : X.α = 0 := by rw [hγ] at ha; grind
  obtain ⟨φb0, φd0⟩ := hf ha hγ
  have hνb : X.νb = 0 := by rw [φb0] at hb; grind
  have hβκ : X.β + X.κb = 0 := Classical.byContradiction fun h => hb1 h hνb
  have νd0 := (hb0 hβκ).2
  have hκd : X.κd = 0 := by rw [νd0, φd0] at hd; grind
  have hδ : X.δ = 0 := Classical.byContradiction fun h => hd1 h hκd
  have κb0 := (hd0 hδ).2
  have hβ : X.β = 0 := by rw [κb0] at hβκ; grind
  exact hout ⟨hα, hβ, hγ, hδ⟩

/-! ## A whole round -/

/-- A linear trail through one round: SL(2) step, Feistel step, cross-mix, rotation.
The round key's SL(2) step multiplies both state rows by `[[m00, m01], [m10, m11]]`;
its rotation multiplies `a` by `r` and `d` by `r'`.  `oa ob oc od` is the round's
output mask. -/
structure RTrail (p : Nat) where
  m00 : Fin p
  m01 : Fin p
  m10 : Fin p
  m11 : Fin p
  r : Fin p
  r' : Fin p
  oa : Fin p
  ob : Fin p
  oc : Fin p
  od : Fin p
  X : XTrail p
  F : FTrail p

namespace RTrail
variable (K₁ K₂ : Fin p) (R : RTrail p)

/-- The round key's linear steps are invertible: determinant 1, and unit rotation
factors.  This holds for every MonsterHash round key (`S^s T^t` has determinant 1, and
`2^s · 2^(61-s) = 2^61 ≡ 1`). -/
def Keyed : Prop :=
  R.m00 * R.m11 - R.m01 * R.m10 = 1 ∧ (∃ s, R.r * s = 1) ∧ (∃ s, R.r' * s = 1)

/-- The pieces fit: the rotation passes the output mask to the cross-mix, whose input
masks are the Feistel trail's output masks, and both inner trails are valid. -/
def Valid : Prop :=
  R.X.α = R.r * R.oa ∧ R.X.β = R.ob ∧ R.X.γ = R.oc ∧ R.X.δ = R.r' * R.od ∧
  R.X.Valid K₂ ∧ R.F.t4 = (R.X.ia K₂, R.X.ib) ∧ R.F.t5 = (R.X.ic K₁ K₂, R.X.idd) ∧
  R.F.Valid

/-- The round's input mask: the SL(2) step moves the Feistel input masks back by the
transposed matrix. -/
def ia : Fin p := R.m00 * R.F.in0.1 + R.m01 * R.F.in0.2
def ib : Fin p := R.m10 * R.F.in0.1 + R.m11 * R.F.in0.2
def ic : Fin p := R.m00 * R.F.in1.1 + R.m01 * R.F.in1.2
def idd : Fin p := R.m10 * R.F.in1.1 + R.m11 * R.F.in1.2

end RTrail

theorem unit_cancel {r s x : Fin p} (hs : r * s = 1) (h : r * x = 0) : x = 0 := by
  have : x = s * (r * x) := by grind
  rw [this, h]; grind

theorem det_cancel {a b c d u v : Fin p} (hdet : a * d - b * c = 1)
    (h1 : a * u + b * v = 0) (h2 : c * u + d * v = 0) : u = 0 ∧ v = 0 := by
  have eu : u = d * (a * u + b * v) - b * (c * u + d * v) := by grind
  have ev : v = a * (c * u + d * v) - c * (a * u + b * v) := by grind
  rw [h1, h2] at eu ev
  exact ⟨by grind, by grind⟩

/-- **A round trail with a nonzero output mask has at least two active Feistel folds
and a nonzero input mask**, for every round key with invertible linear steps. -/
theorem round_two_active (K₁ K₂ : Fin p) (R : RTrail p) (hk : R.Keyed)
    (hv : R.Valid K₁ K₂) (hout : ¬(R.oa = 0 ∧ R.ob = 0 ∧ R.oc = 0 ∧ R.od = 0)) :
    2 ≤ R.F.active ∧ ¬(R.ia = 0 ∧ R.ib = 0 ∧ R.ic = 0 ∧ R.idd = 0) := by
  obtain ⟨hdet, ⟨s, hs⟩, ⟨s', hs'⟩⟩ := hk
  obtain ⟨eα, eβ, eγ, eδ, hX, et4, et5, hF⟩ := hv
  have hXout : ¬(R.X.α = 0 ∧ R.X.β = 0 ∧ R.X.γ = 0 ∧ R.X.δ = 0) := by
    rintro ⟨z1, z2, z3, z4⟩
    apply hout
    exact ⟨unit_cancel hs (eα ▸ z1), eβ ▸ z2, eγ ▸ z3, unit_cancel hs' (eδ ▸ z4)⟩
  have hXin := xm_nonzero K₁ K₂ R.X hX hXout
  have hFout : ¬(R.F.t4 = (0, 0) ∧ R.F.t5 = (0, 0)) := by
    rintro ⟨z4, z5⟩
    rw [et4, Prod.mk.injEq] at z4
    rw [et5, Prod.mk.injEq] at z5
    exact hXin ⟨z4.1, z4.2, z5.1, z5.2⟩
  obtain ⟨hact, hin⟩ := feistel_two_active R.F hF hFout
  refine ⟨hact, ?_⟩
  rintro ⟨z1, z2, z3, z4⟩
  apply hin
  simp only [RTrail.ia, RTrail.ib, RTrail.ic, RTrail.idd] at z1 z2 z3 z4
  obtain ⟨u0, v0⟩ := det_cancel hdet z1 z2
  obtain ⟨u1, v1⟩ := det_cancel hdet z3 z4
  exact ⟨Prod.ext u0 v0, Prod.ext u1 v1⟩

/-! ## Many rounds -/

/-- Round `S` comes right before round `R`: its output mask is `R`'s input mask. -/
def Links (R S : RTrail p) : Prop :=
  S.oa = R.ia ∧ S.ob = R.ib ∧ S.oc = R.ic ∧ S.od = R.idd

/-- A trail through several rounds, listed from the last round to the first. -/
def Chain (K₁ K₂ : Fin p) : List (RTrail p) → Prop
  | [] => True
  | [R] => R.Keyed ∧ R.Valid K₁ K₂
  | R :: S :: rest => R.Keyed ∧ R.Valid K₁ K₂ ∧ Links R S ∧ Chain K₁ K₂ (S :: rest)

/-- **Theorem I.** A linear trail through `r` rounds (the last one `R`, then `L`) with a
nonzero output mask activates at least `2r` Feistel folds. -/
theorem chain_active (K₁ K₂ : Fin p) : ∀ (L : List (RTrail p)) (R : RTrail p),
    Chain K₁ K₂ (R :: L) → ¬(R.oa = 0 ∧ R.ob = 0 ∧ R.oc = 0 ∧ R.od = 0) →
    2 * (L.length + 1) ≤ ((R :: L).map (fun T => T.F.active)).sum
  | [], R, hc, hout => by
    obtain ⟨hk, hv⟩ := hc
    have := (round_two_active K₁ K₂ R hk hv hout).1
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_nil]
    omega
  | S :: rest, R, hc, hout => by
    obtain ⟨hk, hv, hl, hc'⟩ := hc
    obtain ⟨hact, hin⟩ := round_two_active K₁ K₂ R hk hv hout
    have hSout : ¬(S.oa = 0 ∧ S.ob = 0 ∧ S.oc = 0 ∧ S.od = 0) := by
      obtain ⟨e1, e2, e3, e4⟩ := hl
      rw [e1, e2, e3, e4]; exact hin
    have ih := chain_active K₁ K₂ rest S hc' hSout
    simp only [List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    omega

end MonsterHash.LinearTrails
