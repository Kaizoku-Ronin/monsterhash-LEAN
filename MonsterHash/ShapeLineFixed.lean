/-
Theorem K, lines: (c, d) fixed.

`ShapeLineSpecial.lean` handles every line along which (c, d) moves after the SL(2) step.  Here
(c, d) is fixed and (a, b) moves in a direction η ≠ 0.  Write R₁ − m = Q₁ (degree 1, top η),
R₂ − m = U + iW (degree 2, top η² up to conjugation) and R₃ − m = X + iY (degree 4, top η⁴ up
to conjugation), all with the fold signs fixed.  Then

    X = Re Q₁ + m + U + U² − W²,     Y = Im Q₁ + m + W + 2σ₃·U·W,

and with A + iB = R₄ − m we have a′ = 196883·A − B² + Y² + X + Y + const and
c′ − 143·a′ = X·Z + (terms of degree ≤ 4) where Z = X + 1 + 2σ₄Y + 4σ₄σ₅Y².

* η⁴ ∉ 𝔽ₚ (Y has degree 4): X is not constant, for if U + U² − W² had degree ≤ 1 its t² and t
  coefficients would cancel exactly, leaving X = Re Q₁ + const, of degree 1.  The degrees of a′
  and c′ − 143·a′ separate (`ag_exact_var`).
* η⁴ ∈ 𝔽ₚ (X has degree 4, Y at most 3):
  - deg Y = 3: the degrees separate as before;
  - deg Y = 1 or 2: a′ has degree 8 + 2·deg Y ≥ 10, and c′ − 143·a′ has degree ≤ 8 but is not
    constant: otherwise Z would be constant, and Z's four top coefficients force η = 0
    (`alg_Z`);
  - Y constant: then W = 0 and η is real, so everything is X², X and U, of degrees 8, 4 and 2,
    and no nonzero combination of a′ and c′ − 143·a′ is constant (`flat_exact`).

Together with `round_no_line_cdmove`: no round maps any line into a line (`round_no_line_all`).
-/
import MonsterHash.ShapeLineSpecial

namespace MonsterHash.Shape
open MonsterHash MonsterHash.Fold MonsterHash.Round MonsterHash.Poly MonsterHash.PolyAlg

set_option linter.unusedSectionVars false

variable {p : Nat} [NeZero p] [Modulus p]
local notation "F" => Fin p

/-! ## Values from coefficients -/

theorem peval_deg1 {q : List F} (h : DegLe q 1) (t : F) : peval q t = coeff q 0 + t * coeff q 1 := by
  rw [peval_split, peval_deg0 (DegLe.drop1 (n := 0) h) t, coeff_drop1]

theorem peval_deg4 {q : List F} (h : DegLe q 4) (t : F) :
    peval q t = coeff q 0 + t * (coeff q 1 + t * (coeff q 2 + t * (coeff q 3 + t * coeff q 4))) := by
  rw [peval_split, peval_split (q.drop 1), peval_split ((q.drop 1).drop 1),
    peval_split (((q.drop 1).drop 1).drop 1),
    peval_deg0 (DegLe.drop1 (n := 0) (DegLe.drop1 (n := 1) (DegLe.drop1 (n := 2)
      (DegLe.drop1 (n := 3) h)))) t]
  simp only [coeff_drop1]

/-! ## One forward step from L − m of degree ≤ 1 and R − m of degree ≤ 2 -/

/-- Coefficients of Re(R′ − m), from L − m = (k₁ + a·t, …) and R − m = U + iW with
U = u₀ + u₁t + u₂t², W = w₀ + w₁t + w₂t². -/
def fx (k₁ a u₀ u₁ u₂ w₀ w₁ w₂ : F) : List F :=
  [k₁ + u₀ + mid p + (u₀ * u₀ - w₀ * w₀), a + u₁ + 2 * (u₀ * u₁ - w₀ * w₁),
   u₂ + (u₁ * u₁ - w₁ * w₁) + 2 * (u₀ * u₂ - w₀ * w₂), 2 * (u₁ * u₂ - w₁ * w₂),
   u₂ * u₂ - w₂ * w₂]

/-- Coefficients of Im(R′ − m), with the fold's sign σ. -/
def fy (σ k₂ b u₀ u₁ u₂ w₀ w₁ w₂ : F) : List F :=
  [k₂ + w₀ + mid p + 2 * σ * (u₀ * w₀), b + w₁ + 2 * σ * (u₀ * w₁ + u₁ * w₀),
   w₂ + 2 * σ * (u₀ * w₂ + u₁ * w₁ + u₂ * w₀), 2 * σ * (u₁ * w₂ + u₂ * w₁), 2 * σ * (u₂ * w₂)]

theorem fwd_coeffs (σ : F) {l r : List F × List F} (hl1 : DegLe (cs l.1) 1)
    (hl2 : DegLe (cs l.2) 1) (hr1 : DegLe (cs r.1) 2) (hr2 : DegLe (cs r.2) 2) (k : Nat) :
    coeff (cs (fwdP σ l r).1) k = coeff (fx (coeff (cs l.1) 0) (coeff (cs l.1) 1)
        (coeff (cs r.1) 0) (coeff (cs r.1) 1) (coeff (cs r.1) 2)
        (coeff (cs r.2) 0) (coeff (cs r.2) 1) (coeff (cs r.2) 2)) k ∧
      coeff (cs (fwdP σ l r).2) k = coeff (fy σ (coeff (cs l.2) 0) (coeff (cs l.2) 1)
        (coeff (cs r.1) 0) (coeff (cs r.1) 1) (coeff (cs r.1) 2)
        (coeff (cs r.2) 0) (coeff (cs r.2) 1) (coeff (cs r.2) 2)) k := by
  have hp4 : 4 < p := by have := Modulus.seven_le (p := p); omega
  have dl1 : DegLe l.1 1 := DegLe.of_sub_const hl1
  have dl2 : DegLe l.2 1 := DegLe.of_sub_const hl2
  have dr1 : DegLe r.1 2 := DegLe.of_sub_const hr1
  have dr2 : DegLe r.2 2 := DegLe.of_sub_const hr2
  have D1 : DegLe (cs (fwdP σ l r).1) 4 := by
    simp only [fwdP]
    exact DegLe.sub_const _ (((dl1.mono (by omega)).add (dr1.mono (by omega))).add
      ((hr1.mul hr1).sub (hr2.mul hr2)))
  have D2 : DegLe (cs (fwdP σ l r).2) 4 := by
    simp only [fwdP]
    exact DegLe.sub_const _ (((dl2.mono (by omega)).add (dr2.mono (by omega))).add
      ((hr1.scale _).mul hr2))
  have v1 := peval_deg1 hl1
  have v2 := peval_deg1 hl2
  have v3 := peval_deg2 hr1
  have v4 := peval_deg2 hr2
  refine ⟨coeff_eq_of_peval D1 (degLe_of_length (by simp [fx])) hp4 (fun t => ?_) k,
    coeff_eq_of_peval D2 (degLe_of_length (by simp [fy])) hp4 (fun t => ?_) k⟩
  · have e1 := v1 t; have e3 := v3 t; have e4 := v4 t
    simp only [fwdP, peval_cs, ctr_def, peval_padd, peval_psub, peval_pmul] at e1 e3 e4 ⊢
    have w1 : peval l.1 t = coeff (cs l.1) 0 + t * coeff (cs l.1) 1 + mid p := by grind
    have w3 : peval r.1 t = coeff (cs r.1) 0 + t * (coeff (cs r.1) 1 + t * coeff (cs r.1) 2) +
      mid p := by grind
    have w4 : peval r.2 t = coeff (cs r.2) 0 + t * (coeff (cs r.2) 1 + t * coeff (cs r.2) 2) +
      mid p := by grind
    rw [w1, w3, w4]
    simp only [fx, peval_cons, peval_nil]; grind
  · have e2 := v2 t; have e3 := v3 t; have e4 := v4 t
    simp only [fwdP, peval_cs, ctr_def, peval_padd, peval_pmul, peval_pscale] at e2 e3 e4 ⊢
    have w2 : peval l.2 t = coeff (cs l.2) 0 + t * coeff (cs l.2) 1 + mid p := by grind
    have w3 : peval r.1 t = coeff (cs r.1) 0 + t * (coeff (cs r.1) 1 + t * coeff (cs r.1) 2) +
      mid p := by grind
    have w4 : peval r.2 t = coeff (cs r.2) 0 + t * (coeff (cs r.2) 1 + t * coeff (cs r.2) 2) +
      mid p := by grind
    rw [w2, w3, w4]
    simp only [fy, peval_cons, peval_nil]; grind

/-! ## Field algebra -/

theorem pm_ne0 {σ : F} (hσ : σ = 1 ∨ σ = -1) : σ ≠ 0 := by
  rcases hσ with rfl | rfl
  · exact one_ne
  · exact neg_one_ne

theorem pm_sq {σ : F} (hσ : σ = 1 ∨ σ = -1) : σ * σ = 1 := by
  rcases hσ with rfl | rfl <;> grind

theorem four_ne : (4 : F) ≠ 0 := by
  have : (4 : F) = 2 * 2 := by grind
  rw [this]; exact mulNZ two_ne two_ne

theorem eight_ne : (8 : F) ≠ 0 := by
  have : (8 : F) = 2 * 4 := by grind
  rw [this]; exact mulNZ two_ne four_ne

theorem sixteen_ne : (16 : F) ≠ 0 := by
  have : (16 : F) = 4 * 4 := by grind
  rw [this]; exact mulNZ four_ne four_ne

/-- **X is not constant when η⁴ ∉ 𝔽ₚ.**  If U + iW has top u₂ + iw₂ with u₂² = w₂² and u₂ ≠ 0,
and the t⁴, t³, t², t coefficients of X = Re Q₁ + m + U + U² − W² all vanish, then the
t-coefficient a of Re Q₁ is 0. -/
theorem alg_x {a u₀ u₁ u₂ w₀ w₁ w₂ : F} (hu : u₂ ≠ 0) (h4 : u₂ * u₂ - w₂ * w₂ = 0)
    (h3 : 2 * (u₁ * u₂ - w₁ * w₂) = 0)
    (h2 : u₂ + (u₁ * u₁ - w₁ * w₁) + 2 * (u₀ * u₂ - w₀ * w₂) = 0)
    (h1 : a + u₁ + 2 * (u₀ * u₁ - w₀ * w₁) = 0) : a = 0 := by
  have e4 : (u₂ - w₂) * (u₂ + w₂) = 0 := by grind
  rcases domL e4 with h | h
  · have hw : w₂ = u₂ := by grind
    subst hw
    have e3 : (2 * w₂) * (u₁ - w₁) = 0 := by grind
    have hw1 : w₁ = u₁ := by have := cancelL (mulNZ two_ne hu) e3; grind
    subst hw1
    have e2 : w₂ * (1 + 2 * (u₀ - w₀)) = 0 := by grind
    have hc := cancelL hu e2
    grind
  · have hw : w₂ = -u₂ := by grind
    subst hw
    have e3 : (2 * u₂) * (u₁ + w₁) = 0 := by grind
    have hw1 : w₁ = -u₁ := by have := cancelL (mulNZ two_ne hu) e3; grind
    subst hw1
    have e2 : u₂ * (1 + 2 * (u₀ + w₀)) = 0 := by grind
    have hc := cancelL hu e2
    grind

/-! Steps of `alg_Z`, each in a small context: `grind` fails on the same identities when the
other hypotheses are in scope. -/

theorem algZ_i4 {σ₄ σ₅ u₂ w₂ y₂ v : F}
    (hu : u₂ = 0) (ey2 : y₂ = w₂ * v)
    (hz4 : u₂ * u₂ - w₂ * w₂ + 4 * σ₄ * σ₅ * (y₂ * y₂) = 0) :
    (w₂ * w₂) * (4 * σ₄ * σ₅ * (v * v) - 1) = 0 := by
  subst hu ey2; grind

theorem algZ_i3 {σ₄ σ₅ ub u₁ u₂ w₁ w₂ y₁ y₂ v : F}
    (hu : u₂ = 0) (hu1 : u₁ = 0) (ey1 : y₁ = ub + w₁ * v) (ey2 : y₂ = w₂ * v)
    (hc : 4 * σ₄ * σ₅ * (v * v) - 1 = 0)
    (hz3 : 2 * (u₁ * u₂ - w₁ * w₂) + 8 * σ₄ * σ₅ * (y₁ * y₂) = 0) :
    (8 * σ₄ * σ₅ * w₂ * v) * ub = 0 := by
  subst hu hu1 ey1 ey2; grind

theorem algZ_i2 {σ₄ σ₅ ub u₀ u₁ u₂ w₀ w₁ w₂ y₀ y₁ y₂ v : F}
    (hu : u₂ = 0) (hu1 : u₁ = 0) (hub : ub = 0) (ey1 : y₁ = ub + w₁ * v)
    (ey2 : y₂ = w₂ * v) (hc : 4 * σ₄ * σ₅ * (v * v) - 1 = 0)
    (hz2 : u₂ + (u₁ * u₁ - w₁ * w₁) + 2 * (u₀ * u₂ - w₀ * w₂) + 2 * σ₄ * y₂ +
      4 * σ₄ * σ₅ * (y₁ * y₁ + 2 * (y₀ * y₂)) = 0) :
    w₂ * (-2 * w₀ + 2 * σ₄ * v + 8 * σ₄ * σ₅ * v * y₀) = 0 := by
  subst hu hu1 hub ey1 ey2; grind

theorem algZ_i1 {σ₄ σ₅ ua ub u₀ u₁ w₀ w₁ y₀ y₁ v : F}
    (hu1 : u₁ = 0) (hub : ub = 0) (ey1 : y₁ = ub + w₁ * v)
    (hε : -2 * w₀ + 2 * σ₄ * v + 8 * σ₄ * σ₅ * v * y₀ = 0)
    (hz1 : ua + u₁ + 2 * (u₀ * u₁ - w₀ * w₁) + 2 * σ₄ * y₁ + 8 * σ₄ * σ₅ * (y₀ * y₁) = 0) :
    ua = 0 := by
  subst hu1 hub ey1; grind

theorem algZ_r4 {σ₃ σ₄ σ₅ u₂ w₀ w₂ y₂ : F}
    (s3 : σ₃ * σ₃ = 1) (hw : w₂ = 0) (ey2 : y₂ = 2 * σ₃ * u₂ * w₀)
    (hz4 : u₂ * u₂ - w₂ * w₂ + 4 * σ₄ * σ₅ * (y₂ * y₂) = 0) :
    (u₂ * u₂) * (1 + 16 * σ₄ * σ₅ * (w₀ * w₀)) = 0 := by
  subst hw ey2; grind

theorem algZ_r3 {σ₃ σ₄ σ₅ ub u₁ u₂ w₀ w₁ w₂ y₁ y₂ : F}
    (s3 : σ₃ * σ₃ = 1) (hw : w₂ = 0) (hw1 : w₁ = 0)
    (ey1 : y₁ = ub + 2 * σ₃ * u₁ * w₀) (ey2 : y₂ = 2 * σ₃ * u₂ * w₀)
    (hc : 1 + 16 * σ₄ * σ₅ * (w₀ * w₀) = 0)
    (hz3 : 2 * (u₁ * u₂ - w₁ * w₂) + 8 * σ₄ * σ₅ * (y₁ * y₂) = 0) :
    (16 * σ₃ * σ₄ * σ₅ * u₂ * w₀) * ub = 0 := by
  subst hw hw1 ey1 ey2; grind

theorem algZ_r2 {σ₃ σ₄ σ₅ ub u₀ u₁ u₂ w₀ w₁ w₂ y₀ y₁ y₂ : F}
    (s3 : σ₃ * σ₃ = 1) (hw : w₂ = 0) (hw1 : w₁ = 0) (hub : ub = 0)
    (ey1 : y₁ = ub + 2 * σ₃ * u₁ * w₀) (ey2 : y₂ = 2 * σ₃ * u₂ * w₀)
    (hc : 1 + 16 * σ₄ * σ₅ * (w₀ * w₀) = 0)
    (hz2 : u₂ + (u₁ * u₁ - w₁ * w₁) + 2 * (u₀ * u₂ - w₀ * w₂) + 2 * σ₄ * y₂ +
      4 * σ₄ * σ₅ * (y₁ * y₁ + 2 * (y₀ * y₂)) = 0) :
    u₂ * (1 + 2 * u₀ + 4 * σ₃ * σ₄ * w₀ + 16 * σ₃ * σ₄ * σ₅ * w₀ * y₀) = 0 := by
  have key : u₂ + (u₁ * u₁ - w₁ * w₁) + 2 * (u₀ * u₂ - w₀ * w₂) + 2 * σ₄ * y₂ +
      4 * σ₄ * σ₅ * (y₁ * y₁ + 2 * (y₀ * y₂)) =
      u₂ * (1 + 2 * u₀ + 4 * σ₃ * σ₄ * w₀ + 16 * σ₃ * σ₄ * σ₅ * w₀ * y₀) +
      u₁ * u₁ * (1 + 16 * σ₄ * σ₅ * (w₀ * w₀)) +
      16 * σ₄ * σ₅ * (u₁ * u₁) * (w₀ * w₀) * (σ₃ * σ₃ - 1) := by
    rw [hw, hw1, ey1, ey2, hub]; clear hz2 hc s3 ey1 ey2 hw hw1 hub; grind
  rw [key, hc, s3] at hz2; clear key hc s3 ey1 ey2 hw hw1 hub; grind

theorem algZ_r1 {σ₃ σ₄ σ₅ ua ub u₀ u₁ w₀ w₁ y₀ y₁ : F}
    (hw1 : w₁ = 0) (hub : ub = 0) (ey1 : y₁ = ub + 2 * σ₃ * u₁ * w₀)
    (hγ : 1 + 2 * u₀ + 4 * σ₃ * σ₄ * w₀ + 16 * σ₃ * σ₄ * σ₅ * w₀ * y₀ = 0)
    (hz1 : ua + u₁ + 2 * (u₀ * u₁ - w₀ * w₁) + 2 * σ₄ * y₁ + 8 * σ₄ * σ₅ * (y₀ * y₁) = 0) :
    ua = 0 := by
  subst hw1 hub ey1; grind

/-- **Z is not constant.**  With η⁴ ∈ 𝔽ₚ (so u₂·w₂ = 0) and deg Y ≤ 2, if the t⁴, t³, t², t
coefficients of Z = X + 1 + 2σ₄Y + 4σ₄σ₅Y² all vanish, then η = (ua, ub) = 0. -/
theorem alg_Z {σ₃ σ₄ σ₅ ua ub u₀ u₁ u₂ w₀ w₁ w₂ y₀ y₁ y₂ : F} (h₃ : σ₃ = 1 ∨ σ₃ = -1)
    (h₄ : σ₄ = 1 ∨ σ₄ = -1) (h₅ : σ₅ = 1 ∨ σ₅ = -1) (hne : u₂ ≠ 0 ∨ w₂ ≠ 0)
    (hlam : u₂ * w₂ = 0) (hy3 : u₁ * w₂ + u₂ * w₁ = 0)
    (hy1 : y₁ = ub + w₁ + 2 * σ₃ * (u₀ * w₁ + u₁ * w₀))
    (hy2 : y₂ = w₂ + 2 * σ₃ * (u₀ * w₂ + u₁ * w₁ + u₂ * w₀))
    (hz4 : u₂ * u₂ - w₂ * w₂ + 4 * σ₄ * σ₅ * (y₂ * y₂) = 0)
    (hz3 : 2 * (u₁ * u₂ - w₁ * w₂) + 8 * σ₄ * σ₅ * (y₁ * y₂) = 0)
    (hz2 : u₂ + (u₁ * u₁ - w₁ * w₁) + 2 * (u₀ * u₂ - w₀ * w₂) + 2 * σ₄ * y₂ +
      4 * σ₄ * σ₅ * (y₁ * y₁ + 2 * (y₀ * y₂)) = 0)
    (hz1 : ua + u₁ + 2 * (u₀ * u₁ - w₀ * w₁) + 2 * σ₄ * y₁ + 8 * σ₄ * σ₅ * (y₀ * y₁) = 0) :
    ua = 0 ∧ ub = 0 := by
  have s3 := pm_sq h₃
  have n3 := pm_ne0 h₃
  have n4 := pm_ne0 h₄
  have n5 := pm_ne0 h₅
  rcases domL hlam with hu | hw
  · have hw : w₂ ≠ 0 := by rcases hne with h | h; exact absurd hu h; exact h
    have hu1 : u₁ = 0 := cancelL hw (by rw [hu] at hy3; grind)
    have ey2 : y₂ = w₂ * (1 + 2 * σ₃ * u₀) := by rw [hu, hu1] at hy2; grind
    have ey1 : y₁ = ub + w₁ * (1 + 2 * σ₃ * u₀) := by rw [hu1] at hy1; grind
    have hc := cancelL (mulNZ hw hw) (algZ_i4 hu ey2 hz4)
    have hv : 1 + 2 * σ₃ * u₀ ≠ 0 := fun h0 => by
      rw [h0] at hc; exact neg_one_ne (p := p) (by grind)
    have hub : ub = 0 := cancelL (mulNZ (mulNZ (mulNZ (mulNZ eight_ne n4) n5) hw) hv)
      (algZ_i3 hu hu1 ey1 ey2 hc hz3)
    have hε := cancelL hw (algZ_i2 hu hu1 hub ey1 ey2 hc hz2)
    exact ⟨algZ_i1 hu1 hub ey1 hε hz1, hub⟩
  · have hu : u₂ ≠ 0 := by rcases hne with h | h; exact h; exact absurd hw h
    have hw1 : w₁ = 0 := cancelL hu (by rw [hw] at hy3; grind)
    have ey2 : y₂ = 2 * σ₃ * u₂ * w₀ := by rw [hw, hw1] at hy2; grind
    have ey1 : y₁ = ub + 2 * σ₃ * u₁ * w₀ := by rw [hw1] at hy1; grind
    have hc := cancelL (mulNZ hu hu) (algZ_r4 s3 hw ey2 hz4)
    have hw0 : w₀ ≠ 0 := fun h0 => by
      rw [h0] at hc; exact one_ne (p := p) (by grind)
    have hub : ub = 0 :=
      cancelL (mulNZ (mulNZ (mulNZ (mulNZ (mulNZ sixteen_ne n3) n4) n5) hu) hw0)
        (algZ_r3 s3 hw hw1 ey1 ey2 hc hz3)
    have hγ := cancelL hu (algZ_r2 s3 hw hw1 hub ey1 ey2 hc hz2)
    exact ⟨algZ_r1 hw1 hub ey1 hγ hz1, hub⟩

/-- **Constant Y.**  With η⁴ ∈ 𝔽ₚ, if Y's t³, t², t coefficients vanish, then W = 0, ub = 0 and
u₂ ≠ 0: the line is real. -/
theorem alg_flat {σ₂ σ₃ ua ub u₀ u₁ u₂ w₀ w₁ w₂ : F} (h₂ : σ₂ = 1 ∨ σ₂ = -1)
    (h₃ : σ₃ = 1 ∨ σ₃ = -1) (hη : ua ≠ 0 ∨ ub ≠ 0) (hu2 : u₂ = ua * ua - ub * ub)
    (hw2 : w₂ = 2 * σ₂ * ua * ub) (hlam : u₂ * w₂ = 0) (hy3 : u₁ * w₂ + u₂ * w₁ = 0)
    (hy2 : w₂ + 2 * σ₃ * (u₀ * w₂ + u₁ * w₁ + u₂ * w₀) = 0)
    (hy1 : ub + w₁ + 2 * σ₃ * (u₀ * w₁ + u₁ * w₀) = 0) :
    u₂ ≠ 0 ∧ w₂ = 0 ∧ w₁ = 0 ∧ w₀ = 0 ∧ ub = 0 := by
  have n2 := pm_ne0 h₂
  have n3 := pm_ne0 h₃
  -- u₂ = 0 forces ua² = ub², and then w₂ = 0 forces η = 0
  have hsq : ua = 0 → ub = 0 → False := fun h1 h2 => by rcases hη with h | h <;> contradiction
  rcases domL hlam with hu | hw
  · exfalso
    have hw : w₂ ≠ 0 := fun h0 => by
      have e : (2 * σ₂) * (ua * ub) = 0 := by grind
      rcases domL (cancelL (mulNZ two_ne n2) e) with h | h
      · subst h; exact hsq rfl (by have : ub * ub = 0 := by grind
                                   rcases domL this with h | h <;> exact h)
      · subst h; exact hsq (by have : ua * ua = 0 := by grind
                               rcases domL this with h | h <;> exact h) rfl
    subst hu
    have hu1 : u₁ = 0 := cancelL hw (by grind)
    subst hu1
    have hv : 1 + 2 * σ₃ * u₀ = 0 := cancelL hw (by grind)
    have hub : ub = 0 := by
      have : ub + w₁ * (1 + 2 * σ₃ * u₀) = 0 := by grind
      rw [hv] at this; grind
    subst hub
    have : ua * ua = 0 := by grind
    rcases domL this with h | h <;> exact hsq h rfl
  · subst hw
    have hu : u₂ ≠ 0 := fun h0 => by
      subst h0
      have e : (2 * σ₂) * (ua * ub) = 0 := by grind
      rcases domL (cancelL (mulNZ two_ne n2) e) with h | h
      · subst h; exact hsq rfl (by have : ub * ub = 0 := by grind
                                   rcases domL this with h | h <;> exact h)
      · subst h; exact hsq (by have : ua * ua = 0 := by grind
                               rcases domL this with h | h <;> exact h) rfl
    have hw1 : w₁ = 0 := cancelL hu (by grind)
    subst hw1
    have hw0 : w₀ = 0 := cancelL (mulNZ (mulNZ two_ne n3) hu) (by grind)
    subst hw0
    exact ⟨hu, rfl, rfl, rfl, by grind⟩

/-! ## Polynomial facts -/

theorem exact_of_coeff {q r : List F} {n : Nat} (h : ∀ k, coeff q k = coeff r k) (hr : Exact r n) :
    Exact q n :=
  ⟨fun k hk => by rw [h]; exact hr.deg k hk, by rw [h]; exact hr.top⟩

/-- a′ has exact degree 2(deg X + deg Y) once deg X + deg Y exceeds the bound n on both. -/
theorem ap_exact_var {H L : List F × List F} {σ₄ : F} (hσ₄ : σ₄ = 1 ∨ σ₄ = -1) {n h r d : Nat}
    (hX : Exact (cs L.1) r) (hY : Exact (cs L.2) d) (hrn : r ≤ n) (hdn : d ≤ n)
    (hrd : n < r + d) (hH1 : DegLe H.1 h) (hH2 : DegLe H.2 h) (hh : h ≤ n) :
    Exact (apP L (fwdP σ₄ H L)) (2 * (r + d)) := by
  have dL1 : DegLe L.1 n := (DegLe.of_sub_const hX.deg).mono hrn
  have dL2 : DegLe L.2 n := (DegLe.of_sub_const hY.deg).mono hdn
  have dX : DegLe (cs L.1) n := hX.deg.mono hrn
  have dY : DegLe (cs L.2) n := hY.deg.mono hdn
  have XY : Exact (pmul (pscale (2 * σ₄) (cs L.1)) (cs L.2)) (r + d) :=
    Exact.mul (hX.scale (two_sig_ne hσ₄)) hY
  have R2 : Exact (fwdP σ₄ H L).2 (r + d) :=
    Exact.low_add ((hH2.mono hh).add dL2) XY (by omega)
  have cR2 : Exact (cs (fwdP σ₄ H L).2) (r + d) := Exact.sub_const _ (by omega) R2
  have R1 : DegLe (fwdP σ₄ H L).1 (2 * n) := by
    have e : 2 * n = n + n := by omega
    rw [e]
    exact (((hH1.mono hh).add dL1).mono (by omega)).add ((dX.mul dX).sub (dY.mul dY))
  have RR : Exact (pmul (cs (fwdP σ₄ H L).2) (cs (fwdP σ₄ H L).2)) (2 * (r + d)) := by
    have := Exact.mul cR2 cR2; rwa [show r + d + (r + d) = 2 * (r + d) by omega] at this
  have YY : DegLe (pmul (cs L.2) (cs L.2)) (2 * n) := by
    have := dY.mul dY; rwa [show n + n = 2 * n by omega] at this
  have inner : Exact (padd (psub (pmul (cs L.2) (cs L.2))
      (pmul (cs (fwdP σ₄ H L).2) (cs (fwdP σ₄ H L).2))) L.2) (2 * (r + d)) :=
    Exact.add_low (Exact.low_sub YY RR (by omega)) dL2 (by omega)
  exact Exact.low_add (dL1.mono (by omega) |>.add (R1.scale _)) inner (by omega)

/-- Z = X + 1 + 2σ₄Y + 4σ₄σ₅Y², from L − m = X + iY. -/
def Zp (σ₄ σ₅ : F) (L : List F × List F) : List F :=
  padd (padd (cs L.1) (pC 1))
    (padd (pscale (2 * σ₄) (cs L.2)) (pscale (4 * σ₄ * σ₅) (pmul (cs L.2) (cs L.2))))

/-- The rest of c′ − 143·a′: U + W + (2σ₅ − 1)Y² + (1 − σ₅)Y + 2σ₅·Y·W + 4m. -/
def Rp (σ₅ : F) (H L : List F × List F) : List F :=
  padd (padd (cs H.1) (cs H.2))
    (padd (padd (pscale (2 * σ₅ - 1) (pmul (cs L.2) (cs L.2))) (pscale (1 - σ₅) (cs L.2)))
      (padd (pscale (2 * σ₅) (pmul (cs L.2) (cs H.2))) (pC (4 * mid p))))

theorem peval_g_split (σ₄ σ₅ : F) (H L : List F × List F) (t : F) :
    peval (gP σ₅ L (fwdP σ₄ H L)) t =
      peval (cs L.1) t * peval (Zp σ₄ σ₅ L) t + peval (Rp σ₅ H L) t := by
  simp only [gP, fwdP, Zp, Rp, peval_padd, peval_psub, peval_pmul, peval_pscale, peval_cs,
    peval_pC, ctr_def]
  have hm := two_mid (p := p)
  generalize peval L.1 t = x at *
  generalize peval L.2 t = y at *
  generalize peval H.1 t = u at *
  generalize peval H.2 t = w at *
  generalize mid p = m at *
  grind

/-- **c′ − 143·a′ is not constant** once Z is not: with X of degree 4 and Y, U, W of degree
≤ 2, c′ − 143·a′ = X·Z + (degree ≤ 4) has degree 4 + deg Z. -/
theorem g_nonconst (hp8 : 8 < p) {σ₄ σ₅ : F} {H L : List F × List F}
    (hX : Exact (cs L.1) 4) (hY : DegLe (cs L.2) 2) (hH1 : DegLe (cs H.1) 2)
    (hH2 : DegLe (cs H.2) 2) (hZ : ¬DegLe (Zp σ₄ σ₅ L) 0) :
    ∃ k, 1 ≤ k ∧ k ≤ 8 ∧ Exact (gP σ₅ L (fwdP σ₄ H L)) k := by
  have dX : DegLe (cs L.1) 4 := hX.deg
  have YY : DegLe (pmul (cs L.2) (cs L.2)) 4 := hY.mul hY
  have dZ : DegLe (Zp σ₄ σ₅ L) 4 :=
    (dX.add ((degLe_pC 1).mono (by omega))).add
      (((hY.scale _).mono (by omega)).add (YY.scale _))
  obtain ⟨z, hz0, hz4, ez⟩ := exists_exact hZ 4 dZ
  have XZ : Exact (pmul (cs L.1) (Zp σ₄ σ₅ L)) (4 + z) := Exact.mul hX ez
  have dR : DegLe (Rp σ₅ H L) 4 :=
    ((hH1.mono (by omega)).add (hH2.mono (by omega))).add
      (((YY.scale _).add ((hY.scale _).mono (by omega))).add
        (((hY.mul hH2).scale _).add ((degLe_pC _).mono (by omega))))
  have S : Exact (padd (pmul (cs L.1) (Zp σ₄ σ₅ L)) (Rp σ₅ H L)) (4 + z) :=
    Exact.add_low XZ dR (by omega)
  -- degree bounds for c′ − 143·a′
  have dL1 : DegLe L.1 4 := DegLe.of_sub_const dX
  have dL2 : DegLe L.2 2 := DegLe.of_sub_const hY
  have dH1 : DegLe H.1 2 := DegLe.of_sub_const hH1
  have dH2 : DegLe H.2 2 := DegLe.of_sub_const hH2
  have R1 : DegLe (fwdP σ₄ H L).1 8 :=
    ((dH1.mono (by omega)).add (dL1.mono (by omega))).add
      ((dX.mul dX).sub ((hY.mul hY).mono (by omega)))
  have R2 : DegLe (fwdP σ₄ H L).2 6 :=
    ((dH2.mono (by omega)).add (dL2.mono (by omega))).add ((dX.scale _).mul hY)
  have dG : DegLe (gP σ₅ L (fwdP σ₄ H L)) 8 :=
    R1.add ((((hY.scale _).mul (R2.sub_const _))).add (R2.mono (by omega)))
  have dS : DegLe (padd (pmul (cs L.1) (Zp σ₄ σ₅ L)) (Rp σ₅ H L)) 8 := S.deg.mono (by omega)
  have eq := coeff_eq_of_peval dG dS hp8 (fun t => by rw [peval_g_split, peval_padd, peval_pmul])
  exact ⟨4 + z, by omega, by omega, exact_of_coeff eq S⟩

/-- Coefficients of Z from those of X (degree ≤ 4) and Y (degree ≤ 2). -/
theorem z_coeffs {σ₄ σ₅ : F} {L : List F × List F} (hX : DegLe (cs L.1) 4)
    (hY : DegLe (cs L.2) 2) (k : Nat) :
    coeff (Zp σ₄ σ₅ L) k = coeff
      [coeff (cs L.1) 0 + 1 + 2 * σ₄ * coeff (cs L.2) 0 +
          4 * σ₄ * σ₅ * (coeff (cs L.2) 0 * coeff (cs L.2) 0),
        coeff (cs L.1) 1 + 2 * σ₄ * coeff (cs L.2) 1 +
          8 * σ₄ * σ₅ * (coeff (cs L.2) 0 * coeff (cs L.2) 1),
        coeff (cs L.1) 2 + 2 * σ₄ * coeff (cs L.2) 2 +
          4 * σ₄ * σ₅ * (coeff (cs L.2) 1 * coeff (cs L.2) 1 +
            2 * (coeff (cs L.2) 0 * coeff (cs L.2) 2)),
        coeff (cs L.1) 3 + 8 * σ₄ * σ₅ * (coeff (cs L.2) 1 * coeff (cs L.2) 2),
        coeff (cs L.1) 4 + 4 * σ₄ * σ₅ * (coeff (cs L.2) 2 * coeff (cs L.2) 2)] k := by
  have hp4 : 4 < p := by have := Modulus.seven_le (p := p); omega
  have YY : DegLe (pmul (cs L.2) (cs L.2)) 4 := hY.mul hY
  have dZ : DegLe (Zp σ₄ σ₅ L) 4 :=
    (hX.add ((degLe_pC 1).mono (by omega))).add
      (((hY.scale _).mono (by omega)).add (YY.scale _))
  refine coeff_eq_of_peval dZ (degLe_of_length (by simp)) hp4 (fun t => ?_) k
  have vX := peval_deg4 hX t
  have vY := peval_deg2 hY t
  simp only [Zp, peval_padd, peval_pmul, peval_pscale, peval_pC, peval_cons, peval_nil]
  rw [vX, vY]
  grind

/-- A crude bound: ν·a′ + μ·(c′ − 143·a′) − e has degree at most 16 when L and H do at most 4. -/
theorem degLe_lin2_16 {H L : List F × List F} {σ₄ σ₅ ν μ e : F} (dH1 : DegLe H.1 4)
    (dH2 : DegLe H.2 4) (dL1 : DegLe L.1 4) (dL2 : DegLe L.2 4) :
    DegLe (lin2 ν μ e (apP L (fwdP σ₄ H L)) (gP σ₅ L (fwdP σ₄ H L))) 16 := by
  have c1 : DegLe (cs L.1) 4 := dL1.sub_const _
  have c2 : DegLe (cs L.2) 4 := dL2.sub_const _
  have R1 : DegLe (fwdP σ₄ H L).1 8 :=
    ((dH1.add dL1).mono (by omega)).add ((c1.mul c1).sub (c2.mul c2))
  have R2 : DegLe (fwdP σ₄ H L).2 8 :=
    ((dH2.add dL2).mono (by omega)).add ((c1.scale _).mul c2)
  have cR2 : DegLe (cs (fwdP σ₄ H L).2) 8 := R2.sub_const _
  have dA : DegLe (apP L (fwdP σ₄ H L)) 16 :=
    ((dL1.mono (by omega)).add ((R1.scale _).mono (by omega))).add
      ((((c2.mul c2).mono (by omega)).sub (cR2.mul cR2)).add (dL2.mono (by omega)))
  have dG : DegLe (gP σ₅ L (fwdP σ₄ H L)) 16 :=
    (R1.mono (by omega)).add ((((c2.scale _).mul cR2).mono (by omega)).add (R2.mono (by omega)))
  exact ((dA.scale _).add (dG.scale _)).add ((degLe_pC _).mono (by omega))

/-- The flat case's last step: no nonzero (ν, μ) kills the X², X and U coefficients. -/
theorem alg_flat_comb {ν μ y₀ σ₄ σ₅ : F} (hνμ : ¬(ν = 0 ∧ μ = 0))
    (hA : ν * (196883 - 4 * (y₀ * y₀)) + μ = 0)
    (hB : ν * (196884 - 4 * σ₄ * y₀ * (mid p + y₀)) +
      μ * (1 + 2 * σ₄ * y₀ + 4 * σ₄ * σ₅ * (y₀ * y₀)) = 0)
    (hG : 196883 * ν + μ = 0) : False := by
  have e : (4 * (y₀ * y₀)) * ν = 0 := by clear hB hνμ; grind
  rcases domL e with h | h
  · have hy : y₀ = 0 := by
      rcases domL (cancelL four_ne h) with h | h <;> exact h
    subst hy
    have hν : ν = 0 := by clear hA hνμ; grind
    subst hν
    exact hνμ ⟨rfl, by clear hA hB; grind⟩
  · subst h
    exact hνμ ⟨rfl, by clear hA hB; grind⟩

/-- **Constant Y.**  If Y is constant and W = 0 while X has degree 4 and U degree 2, then
ν·a′ + μ·(c′ − 143·a′) − e = A·X² + B·X + G·U + const, and (A, B, G) ≠ 0. -/
theorem flat_exact (hp16 : 16 < p) {σ₄ σ₅ : F} (h₄ : σ₄ = 1 ∨ σ₄ = -1)
    {H L : List F × List F} {ν μ e : F} (hνμ : ¬(ν = 0 ∧ μ = 0)) (hX : Exact (cs L.1) 4)
    (hU : Exact (cs H.1) 2) (hY : DegLe (cs L.2) 0) (hW : ∀ k, coeff (cs H.2) k = 0) :
    ∃ d, 1 ≤ d ∧ d ≤ 8 ∧ Exact (lin2 ν μ e (apP L (fwdP σ₄ H L)) (gP σ₅ L (fwdP σ₄ H L))) d := by
  have s4 := pm_sq h₄
  generalize hy0 : coeff (cs L.2) 0 = y₀
  let A : F := ν * (196883 - 4 * (y₀ * y₀)) + μ
  let B : F := ν * (196884 - 4 * σ₄ * y₀ * (mid p + y₀)) +
    μ * (1 + 2 * σ₄ * y₀ + 4 * σ₄ * σ₅ * (y₀ * y₀))
  let G : F := 196883 * ν + μ
  let C : F := ν * (2 * mid p + 196883 * (2 * mid p - y₀ * y₀) + y₀ * y₀ -
      (mid p + y₀) * (mid p + y₀) + y₀) +
    μ * (4 * mid p - y₀ * y₀ + 2 * σ₅ * y₀ * (mid p + y₀) + y₀) - e
  let P : List F := padd (padd (pscale A (pmul (cs L.1) (cs L.1))) (pscale B (cs L.1)))
    (padd (pscale G (cs H.1)) (pC C))
  have vY : ∀ t, peval (cs L.2) t = y₀ := fun t => by rw [peval_deg0 hY t, hy0]
  have vW : ∀ t, peval (cs H.2) t = 0 := peval_allzero _ hW
  have ev : ∀ t, peval (lin2 ν μ e (apP L (fwdP σ₄ H L)) (gP σ₅ L (fwdP σ₄ H L))) t =
      peval P t := by
    intro t
    have e1 := vY t
    have e2 := vW t
    simp only [lin2, apP, gP, fwdP, P, peval_padd, peval_psub, peval_pmul, peval_pscale,
      peval_cs, peval_pC, ctr_def] at e1 e2 ⊢
    have hm := two_mid (p := p)
    have l2 : peval L.2 t = y₀ + mid p := by clear e2; grind
    have h2 : peval H.2 t = mid p := by clear e1 l2; grind
    rw [l2, h2]
    simp only [A, B, G, C]
    generalize peval L.1 t = x
    generalize peval H.1 t = u
    clear e1 e2 l2 h2 vY vW hy0 hX hU hY hW hνμ
    grind
  -- P has an exact degree
  have dX : DegLe (cs L.1) 4 := hX.deg
  have dU : DegLe (cs H.1) 2 := hU.deg
  have XX : Exact (pmul (cs L.1) (cs L.1)) 8 := Exact.mul hX hX
  have hP : ∃ d, 1 ≤ d ∧ d ≤ 8 ∧ Exact P d := by
    have tail : DegLe (padd (pscale G (cs H.1)) (pC C)) 2 :=
      (dU.scale _).add ((degLe_pC _).mono (by omega))
    by_cases hA : A = 0
    · have z1 : DegLe (pscale A (pmul (cs L.1) (cs L.1))) 0 := by
        rw [hA]; exact degLe_scale_zero _
      by_cases hB : B = 0
      · have z2 : DegLe (pscale B (cs L.1)) 0 := by rw [hB]; exact degLe_scale_zero _
        by_cases hG : G = 0
        · exact absurd (alg_flat_comb hνμ hA hB hG) id
        · refine ⟨2, by omega, by omega, Exact.low_add (z1.add z2) ?_ (by omega)⟩
          exact Exact.add_low (hU.scale hG) (degLe_pC _) (by omega)
      · refine ⟨4, by omega, by omega, Exact.add_low ?_ tail (by omega)⟩
        exact Exact.low_add z1 (hX.scale hB) (by omega)
    · refine ⟨8, by omega, Nat.le_refl _, Exact.add_low ?_ tail (by omega)⟩
      exact Exact.add_low (XX.scale hA) (dX.scale _) (by omega)
  obtain ⟨d, hd1, hd8, eP⟩ := hP
  have dQ := degLe_lin2_16 (ν := ν) (μ := μ) (e := e) (σ₄ := σ₄) (σ₅ := σ₅)
    ((DegLe.of_sub_const dU).mono (by omega))
    ((DegLe.of_sub_const (n := 0) (fun k _ => hW k)).mono (by omega))
    (DegLe.of_sub_const dX) ((DegLe.of_sub_const hY).mono (by omega))
  have eq := coeff_eq_of_peval dQ (eP.deg.mono (by omega)) hp16 ev
  exact ⟨d, hd1, hd8, exact_of_coeff eq eP⟩

/-! ## Every sign pattern separates -/

/-- The case analysis, for polynomials H₂ (= R₁), H₃ (= R₂), H₄ (= R₃) given only through their
tops and the coefficient formulas of R₃ − m. -/
theorem fixed_core (hp16 : 16 < p) {ua ub : F} (hη : ua ≠ 0 ∨ ub ≠ 0) {ν μ e : F}
    (hνμ : ¬(ν = 0 ∧ μ = 0)) {σ₂ σ₃ σ₄ σ₅ : F} (h₂ : σ₂ = 1 ∨ σ₂ = -1)
    (h₃ : σ₃ = 1 ∨ σ₃ = -1) (h₄ : σ₄ = 1 ∨ σ₄ = -1) (h₅ : σ₅ = 1 ∨ σ₅ = -1)
    {H₂ H₃ H₄ : List F × List F} (dU : DegLe (cs H₃.1) 2) (dW : DegLe (cs H₃.2) 2)
    (dX : DegLe (cs H₄.1) 4) (dY : DegLe (cs H₄.2) 4)
    (ta : coeff (cs H₂.1) 1 = ua) (tb : coeff (cs H₂.2) 1 = ub)
    (tu : coeff (cs H₃.1) 2 = (sqs σ₂ (ua, ub)).1) (tw : coeff (cs H₃.2) 2 = (sqs σ₂ (ua, ub)).2)
    (tx : coeff (cs H₄.1) 4 = (sqs σ₃ (sqs σ₂ (ua, ub))).1)
    (ty : coeff (cs H₄.2) 4 = (sqs σ₃ (sqs σ₂ (ua, ub))).2)
    (cf : ∀ k, coeff (cs H₄.1) k = coeff (fx (coeff (cs H₂.1) 0) (coeff (cs H₂.1) 1)
        (coeff (cs H₃.1) 0) (coeff (cs H₃.1) 1) (coeff (cs H₃.1) 2)
        (coeff (cs H₃.2) 0) (coeff (cs H₃.2) 1) (coeff (cs H₃.2) 2)) k ∧
      coeff (cs H₄.2) k = coeff (fy σ₃ (coeff (cs H₂.2) 0) (coeff (cs H₂.2) 1)
        (coeff (cs H₃.1) 0) (coeff (cs H₃.1) 1) (coeff (cs H₃.1) 2)
        (coeff (cs H₃.2) 0) (coeff (cs H₃.2) 1) (coeff (cs H₃.2) 2)) k) :
    ∃ d, d ≤ 32 ∧ Exact (lin2 ν μ e (apP H₄ (fwdP σ₄ H₃ H₄)) (gP σ₅ H₄ (fwdP σ₄ H₃ H₄))) d := by
  have hp8 : 8 < p := by omega
  have n3 := pm_ne0 h₃
  have hnη : ua * ua + ub * ub ≠ 0 := sumsq_ne hη
  have hn2 : (sqs σ₂ (ua, ub)).1 * (sqs σ₂ (ua, ub)).1 +
      (sqs σ₂ (ua, ub)).2 * (sqs σ₂ (ua, ub)).2 ≠ 0 := by
    rw [sqs_norm h₂]; exact mul_self_ne hnη
  have hn3 : (sqs σ₃ (sqs σ₂ (ua, ub))).1 * (sqs σ₃ (sqs σ₂ (ua, ub))).1 +
      (sqs σ₃ (sqs σ₂ (ua, ub))).2 * (sqs σ₃ (sqs σ₂ (ua, ub))).2 ≠ 0 := by
    rw [sqs_norm h₃, sqs_norm h₂]; exact mul_self_ne (mul_self_ne hnη)
  have dH3a : DegLe H₃.1 2 := DegLe.of_sub_const dU
  have dH3b : DegLe H₃.2 2 := DegLe.of_sub_const dW
  by_cases hB : (sqs σ₃ (sqs σ₂ (ua, ub))).2 = 0
  · -- η⁴ ∈ 𝔽ₚ: X has degree 4, Y at most 3
    have hX1 : (sqs σ₃ (sqs σ₂ (ua, ub))).1 ≠ 0 := fun h0 => hn3 (by rw [h0, hB]; grind)
    have eX : Exact (cs H₄.1) 4 := ⟨dX, by rw [tx]; exact hX1⟩
    have y4 : coeff (cs H₄.2) 4 = 0 := ty.trans hB
    have dY3 : DegLe (cs H₄.2) 3 := fun k hk => by
      rcases Nat.lt_or_ge 4 k with h | h
      · exact dY k h
      · have : k = 4 := by omega
        subst this; exact y4
    by_cases hY2 : DegLe (cs H₄.2) 2
    · -- Y's t³ coefficient vanishes
      have y3 : coeff (cs H₄.2) 3 = 0 := hY2 3 (by omega)
      rw [(cf 3).2] at y3
      rw [(cf 4).2] at y4
      simp only [fy, coeff_cons_succ, coeff_cons_zero] at y3 y4
      have hlam : coeff (cs H₃.1) 2 * coeff (cs H₃.2) 2 = 0 := cancelL (mulNZ two_ne n3) y4
      have hy3 : coeff (cs H₃.1) 1 * coeff (cs H₃.2) 2 + coeff (cs H₃.1) 2 * coeff (cs H₃.2) 1 =
          0 := cancelL (mulNZ two_ne n3) y3
      have hne : coeff (cs H₃.1) 2 ≠ 0 ∨ coeff (cs H₃.2) 2 ≠ 0 := by
        rw [tu, tw]; exact ne_zero_of_sumsq hn2
      by_cases hY0 : DegLe (cs H₄.2) 0
      · -- Y constant: the line is real and W = 0
        have y1 : coeff (cs H₄.2) 1 = 0 := hY0 1 (by omega)
        have y2 : coeff (cs H₄.2) 2 = 0 := hY0 2 (by omega)
        rw [(cf 1).2] at y1
        rw [(cf 2).2] at y2
        simp only [fy, coeff_cons_succ, coeff_cons_zero] at y1 y2
        rw [tb] at y1
        have hu2 : coeff (cs H₃.1) 2 = ua * ua - ub * ub := by rw [tu]; simp only [sqs]
        have hw2 : coeff (cs H₃.2) 2 = 2 * σ₂ * ua * ub := by rw [tw]; simp only [sqs]
        obtain ⟨hu2n, hw2z, hw1z, hw0z, -⟩ := alg_flat h₂ h₃ hη hu2 hw2 hlam hy3 y2 y1
        have hW : ∀ k, coeff (cs H₃.2) k = 0 := fun k => by
          match k with
          | 0 => exact hw0z
          | 1 => exact hw1z
          | 2 => exact hw2z
          | k + 3 => exact dW (k + 3) (by omega)
        obtain ⟨d, -, hd8, hq⟩ := flat_exact hp16 h₄ (σ₅ := σ₅) (e := e) hνμ eX ⟨dU, hu2n⟩ hY0 hW
        exact ⟨d, by omega, hq⟩
      · -- deg Y = 1 or 2
        obtain ⟨d, hd0, hd2, eY⟩ := exists_exact hY0 2 hY2
        have ea := ap_exact_var (n := 4) (h := 2) h₄ eX eY (Nat.le_refl _) (by omega) (by omega)
          dH3a dH3b (by omega)
        have nZ : ¬DegLe (Zp σ₄ σ₅ H₄) 0 := by
          intro hz
          have z1 := hz 1 (by omega)
          have z2 := hz 2 (by omega)
          have z3 := hz 3 (by omega)
          have z4 := hz 4 (by omega)
          rw [z_coeffs dX hY2] at z1 z2 z3 z4
          simp only [coeff_cons_succ, coeff_cons_zero] at z1 z2 z3 z4
          rw [(cf 1).1] at z1
          rw [(cf 2).1] at z2
          rw [(cf 3).1] at z3
          rw [(cf 4).1] at z4
          simp only [fx, coeff_cons_succ, coeff_cons_zero] at z1 z2 z3 z4
          have hy1 := (cf 1).2
          have hy2 := (cf 2).2
          simp only [fy, coeff_cons_succ, coeff_cons_zero] at hy1 hy2
          obtain ⟨ha0, hb0⟩ := alg_Z h₃ h₄ h₅ hne hlam hy3 hy1 hy2 z4 z3 z2 z1
          rw [ta] at ha0
          rw [tb] at hb0
          rcases hη with h | h <;> contradiction
        obtain ⟨k, hk1, hk8, eg⟩ := g_nonconst hp8 eX hY2 dU dW nZ
        obtain ⟨d', -, hd'2, hq⟩ := lin2_exact ea eg (by omega) hk1 hνμ (e := e)
        exact ⟨d', by omega, hq⟩
    · -- deg Y = 3
      obtain ⟨d, hd2, hd3, eY⟩ := exists_exact hY2 3 dY3
      have hd : d = 3 := by omega
      subst hd
      obtain ⟨ea, eg⟩ := ag_exact_var (n := 4) (h := 2) h₄ h₅ eX eY (Nat.le_refl _) (by omega)
        (by omega) dH3a dH3b (by omega)
      obtain ⟨d', -, hd'2, hq⟩ := lin2_exact ea eg (by omega) (by omega) hνμ (e := e)
      exact ⟨d', by omega, hq⟩
  · -- η⁴ ∉ 𝔽ₚ: Y has degree 4 and X is not constant
    have eY : Exact (cs H₄.2) 4 := ⟨dY, by rw [ty]; exact hB⟩
    have hu2 : (sqs σ₂ (ua, ub)).1 ≠ 0 := fun h0 => hB (by
      simp only [sqs] at h0 ⊢; rw [h0]; grind)
    have hua : ua ≠ 0 := fun h0 => hB (by simp only [sqs, h0]; grind)
    have nX : ¬DegLe (cs H₄.1) 0 := by
      intro h0
      have x1 : coeff (cs H₄.1) 1 = 0 := h0 1 (by omega)
      have x2 : coeff (cs H₄.1) 2 = 0 := h0 2 (by omega)
      have x3 : coeff (cs H₄.1) 3 = 0 := h0 3 (by omega)
      have x4 : coeff (cs H₄.1) 4 = 0 := h0 4 (by omega)
      rw [(cf 1).1] at x1
      rw [(cf 2).1] at x2
      rw [(cf 3).1] at x3
      rw [(cf 4).1] at x4
      simp only [fx, coeff_cons_succ, coeff_cons_zero] at x1 x2 x3 x4
      have := alg_x (by rw [tu]; exact hu2) x4 x3 x2 x1
      rw [ta] at this
      exact hua this
    obtain ⟨r, hr0, hr4, eX⟩ := exists_exact nX 4 dX
    obtain ⟨ea, eg⟩ := ag_exact_var (n := 4) (h := 2) h₄ h₅ eX eY hr4 (Nat.le_refl _) (by omega)
      dH3a dH3b (by omega)
    obtain ⟨d', -, hd'2, hq⟩ := lin2_exact ea eg (by omega) (by omega) hνμ (e := e)
    exact ⟨d', by omega, hq⟩

/-- **Lines with (c, d) fixed.**  Along a line whose (c, d)-direction is 0 and whose
(a, b)-direction is not, every sign pattern gives ν·a′ + μ·(c′ − 143·a′) − e an exact degree
between 1 and 16. -/
theorem lineQ_exact_fixed (hp16 : 16 < p) {x₀ u : St p} (hc : u.c = 0) (hd : u.d = 0)
    (hη : u.a ≠ 0 ∨ u.b ≠ 0) {ν μ e : F} (hνμ : ¬(ν = 0 ∧ μ = 0)) (σ₁ : F) {σ₂ σ₃ σ₄ σ₅ : F}
    (h₂ : σ₂ = 1 ∨ σ₂ = -1) (h₃ : σ₃ = 1 ∨ σ₃ = -1) (h₄ : σ₄ = 1 ∨ σ₄ = -1)
    (h₅ : σ₅ = 1 ∨ σ₅ = -1) :
    ∃ d, d ≤ 32 ∧ Exact (lineQ ν μ e x₀ u σ₁ σ₂ σ₃ σ₄ σ₅) d := by
  have hu1 : lh1 x₀ u = ([x₀.c, 0], [x₀.d, 0]) := by simp only [lh1, hc, hd]
  simp only [lineQ, fwd4, hu1]
  obtain ⟨t2a, t2b⟩ := fwd_top_const σ₁ (l := lh0 x₀ u) (r := ([x₀.c, 0], [x₀.d, 0]))
    (z := (u.a, u.b)) (top_lin x₀.a u.a) (top_lin x₀.b u.b) (degLe_lin0 x₀.c) (degLe_lin0 x₀.d)
  generalize fwdP σ₁ (lh0 x₀ u) ([x₀.c, 0], [x₀.d, 0]) = H₂ at t2a t2b ⊢
  obtain ⟨t3a, t3b⟩ := fwd_top σ₂ (l := ([x₀.c, 0], [x₀.d, 0])) (r := H₂) (n := 1)
    (Nat.le_refl _) t2a t2b (degLe_lin0 x₀.c) (degLe_lin0 x₀.d) (by omega)
  generalize fwdP σ₂ ([x₀.c, 0], [x₀.d, 0]) H₂ = H₃ at t3a t3b ⊢
  obtain ⟨t4a, t4b⟩ := fwd_top σ₃ (l := H₂) (r := H₃) (n := 2 * 1) (by omega) t3a t3b
    (DegLe.of_sub_const t2a.deg) (DegLe.of_sub_const t2b.deg) (by omega)
  have cf := fwd_coeffs σ₃ (l := H₂) (r := H₃) t2a.deg t2b.deg t3a.deg t3b.deg
  generalize fwdP σ₃ H₂ H₃ = H₄ at t4a t4b cf ⊢
  exact fixed_core hp16 hη hνμ h₂ h₃ h₄ h₅ t3a.deg t3b.deg t4a.deg t4b.deg t2a.top t2b.top
    t3a.top t3b.top t4a.top t4b.top cf

/-! ## The round -/

/-- **Theorem K, lines with (c, d) fixed.**  For every prime p ≡ 3 (mod 4) above 1024 and every
key with `Key.Lin`: no round maps a line into a line when, after the SL(2) step, (c, d) is fixed
along it and (a, b) moves.  The XOR steps are not used. -/
theorem round_no_line_cdfixed (hp : 1024 < p) {K : Key p} (hK : K.Lin) {x₀ u w₀ w₁ : St p}
    (hc : (sl2Step K.M u).c = 0) (hd : (sl2Step K.M u).d = 0)
    (hη : (sl2Step K.M u).a ≠ 0 ∨ (sl2Step K.M u).b ≠ 0)
    (h : ∀ t, ∃ s, round K (ln x₀ u t) = ln w₀ w₁ s) : False := by
  obtain ⟨ν, μ, e, hνμ, hcore⟩ := round_line_core hK h
  exact line_core_of hp K (fun σ₁ _ _ _ _ _ h₂ h₃ h₄ h₅ =>
    lineQ_exact_fixed (by omega) hc hd hη hνμ σ₁ h₂ h₃ h₄ h₅) hcore

/-- The SL(2) step sends a nonzero direction to a nonzero direction. -/
theorem nz_sl2 {M : Mat p} (hM : M.det = 1) {u : St p} (hu : NZ u) : NZ (sl2Step M u) := by
  intro ⟨ha, hb, hc, hd⟩
  apply hu
  have e := sl2_left_inv M hM u
  generalize sl2Step M u = v at e ha hb hc hd
  subst e
  simp only [sl2Step, ha, hb, hc, hd]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

/-- **Theorem K, lines.**  For every prime p ≡ 3 (mod 4) above 1025 and every key with
`Key.Lin`: no round maps a line into a line.  The XOR steps are not used. -/
theorem round_no_line_all (hp : 1025 < p) {K : Key p} (hK : K.Lin) {x₀ u w₀ w₁ : St p}
    (hu : NZ u) (h : ∀ t, ∃ s, round K (ln x₀ u t) = ln w₀ w₁ s) : False := by
  have hu' := nz_sl2 hK.det hu
  by_cases hcd : (sl2Step K.M u).c ≠ 0 ∨ (sl2Step K.M u).d ≠ 0
  · exact round_no_line_cdmove hp hK hcd h
  · have hc : (sl2Step K.M u).c = 0 :=
      Classical.byContradiction fun h0 => hcd (Or.inl h0)
    have hd : (sl2Step K.M u).d = 0 :=
      Classical.byContradiction fun h0 => hcd (Or.inr h0)
    have hη : (sl2Step K.M u).a ≠ 0 ∨ (sl2Step K.M u).b ≠ 0 := by
      apply Classical.byContradiction
      intro hn
      apply hu'
      exact ⟨Classical.byContradiction fun h0 => hn (Or.inl h0),
        Classical.byContradiction fun h0 => hn (Or.inr h0), hc, hd⟩
    exact round_no_line_cdfixed (by omega) hK hc hd hη h

/-- **Theorem K for MonsterHash v1.0, lines.**  No round of the v1.0 permutation maps a line
into a line. -/
theorem v10_round_no_line_all (i : Nat) {x₀ u w₀ w₁ : St P127} (hu : NZ u)
    (h : ∀ t, ∃ s, round (V10.key i) (ln x₀ u t) = ln w₀ w₁ s) : False :=
  round_no_line_all (by decide) (V10.key_valid i).toLin hu h

end MonsterHash.Shape
