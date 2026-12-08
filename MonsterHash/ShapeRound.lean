/-
Theorem K: no hyperplane survives a whole round, through the XOR.

A round is `rotStep ∘ crossMix ∘ feistel4 ∘ sl2Step`.  The SL(2) step and the rotation are
linear, and the cross-mix's two XOR steps only touch b and d.  On two hyperplanes of the
cross-mix's output the inverse cross-mix needs no XOR at all:

* on H₂ = {d′ = 168·b′} it is (b, d) = (b′, 0), because x ⊕ x = 0 and x ⊕ 0 = x;
* on H₁ = {b′ = 0} it is (b, d) = (744·d′, d′), because x ⊕ 0 = x and 0 ⊕ X = X.

`Slices` records exactly these four facts; the repaired XOR has them at every Mersenne prime
(`slices_key127` for 2¹²⁷ − 1).  So if a round mapped a hyperplane onto a hyperplane W,
four inverse Feistel steps would map a whole line or plane of states with fixed (b, d) — the
image of W ∩ H₂ or W ∩ H₁ — into a hyperplane.  They do not (`hstar`): along a line with b and
d fixed, after fixing each fold's sign, the four coordinates are polynomials of distinct exact
degrees, between 2 and 16.  A nonzero functional of them is then a nonzero polynomial of degree
at most 16 for each of the 16 sign patterns, so it is constant on at most 256 points.

`round_no_hyperplane`: for every prime p ≡ 3 (mod 4) with p > 256 and every valid key with the
slice facts, no round maps a hyperplane onto a hyperplane.  `v10_round_no_hyperplane` applies
it to every round of MonsterHash v1.0.
-/
import MonsterHash.PolyAlg
import MonsterHash.ShapeSteps
import MonsterHash.V10

namespace MonsterHash.Shape
open MonsterHash MonsterHash.Fold MonsterHash.Round MonsterHash.Poly MonsterHash.PolyAlg

set_option linter.unusedSectionVars false

variable {p : Nat} [NeZero p] [Modulus p]
local notation "F" => Fin p

/-! ## One inverse Feistel step on polynomials, with the fold's sign fixed -/

/-- `q − m`. -/
def cs (q : List F) : List F := psub q (pC (mid p))

/-- The inverse Feistel step on a pair of polynomial coordinates: from `(h, hn)` = (L, R) it
gives `hn − K(h)`, with the fold's quadrant sign fixed to `σ`. -/
def backP (σ : F) (hn h : List F × List F) : List F × List F :=
  (psub (psub hn.1 h.1) (psub (pmul (cs h.1) (cs h.1)) (pmul (cs h.2) (cs h.2))),
   psub (psub hn.2 h.2) (pmul (pscale (2 * σ) (cs h.1)) (cs h.2)))

theorem peval_cs (q : List F) (t : F) : peval (cs q) t = ctr (peval q t) := by
  simp only [cs, peval_psub, peval_pC, ctr_def]

/-- Where the sign is right, the polynomial step is the inverse Feistel step. -/
theorem back_eval (hn h : List F × List F) (t : F) :
    feistelRoundInv ⟨peval h.1 t, peval h.2 t, peval hn.1 t, peval hn.2 t⟩ =
      ⟨peval (backP (sig (peval h.1 t, peval h.2 t)) hn h).1 t,
        peval (backP (sig (peval h.1 t, peval h.2 t)) hn h).2 t, peval h.1 t, peval h.2 t⟩ := by
  simp only [feistelRoundInv, backP, bsFold_fst, bsFold_snd, sig, peval_psub, peval_pmul,
    peval_pscale, peval_cs, St.mk.injEq]
  refine ⟨?_, ?_, trivial, trivial⟩ <;> grind

/-- Four inverse steps from L = h₄, R = h₅, with signs σ₄, σ₃, σ₂, σ₁: the pairs (h₀, h₁). -/
def out4 (σ₄ σ₃ σ₂ σ₁ : F) (h₄ h₅ : List F × List F) : (List F × List F) × (List F × List F) :=
  let h₃ := backP σ₄ h₅ h₄
  let h₂ := backP σ₃ h₄ h₃
  let h₁ := backP σ₂ h₃ h₂
  (backP σ₁ h₂ h₁, h₁)

theorem out4_eval (h₄ h₅ : List F × List F) (t : F) :
    ∃ σ₄ σ₃ σ₂ σ₁ : F, (σ₄ = 1 ∨ σ₄ = -1) ∧ (σ₃ = 1 ∨ σ₃ = -1) ∧ (σ₂ = 1 ∨ σ₂ = -1) ∧
      (σ₁ = 1 ∨ σ₁ = -1) ∧
      feistel4Inv ⟨peval h₄.1 t, peval h₄.2 t, peval h₅.1 t, peval h₅.2 t⟩ =
        ⟨peval (out4 σ₄ σ₃ σ₂ σ₁ h₄ h₅).1.1 t, peval (out4 σ₄ σ₃ σ₂ σ₁ h₄ h₅).1.2 t,
          peval (out4 σ₄ σ₃ σ₂ σ₁ h₄ h₅).2.1 t, peval (out4 σ₄ σ₃ σ₂ σ₁ h₄ h₅).2.2 t⟩ := by
  let σ₄ := sig (peval h₄.1 t, peval h₄.2 t)
  let h₃ := backP σ₄ h₅ h₄
  let σ₃ := sig (peval h₃.1 t, peval h₃.2 t)
  let h₂ := backP σ₃ h₄ h₃
  let σ₂ := sig (peval h₂.1 t, peval h₂.2 t)
  let h₁ := backP σ₂ h₃ h₂
  let σ₁ := sig (peval h₁.1 t, peval h₁.2 t)
  refine ⟨σ₄, σ₃, σ₂, σ₁, sig_cases _, sig_cases _, sig_cases _, sig_cases _, ?_⟩
  simp only [feistel4Inv]
  rw [back_eval h₅ h₄ t, back_eval h₄ h₃ t, back_eval h₃ h₂ t, back_eval h₂ h₁ t]
  rfl

/-! ## Degrees through one step -/

theorem two_sig_ne {σ : F} (hσ : σ = 1 ∨ σ = -1) : 2 * σ ≠ 0 := by
  rcases hσ with rfl | rfl
  · have := two_ne (p := p); grind
  · have := (Modulus.two_three_mul_ne (p := p) Modulus.neg_one_ne_zero).1; grind

/-- **The step in the real-dominant regime.**  If `L − m` has exact degrees (r, i) with
i < r, and R is of lower degree, the new L − m has exact degrees (2r, r + i). -/
theorem step_rd {σ : F} (hσ : σ = 1 ∨ σ = -1) {hn h : List F × List F} {r i a b : Nat}
    (hr : 1 ≤ r) (hir : i < r) (hX : Exact (cs h.1) r) (hY : Exact (cs h.2) i)
    (ha : DegLe hn.1 a) (hb : DegLe hn.2 b) (ha' : a < 2 * r) (hb' : b < r + i) :
    Exact (cs (backP σ hn h).1) (2 * r) ∧ Exact (cs (backP σ hn h).2) (r + i) := by
  have h1 : DegLe h.1 r := DegLe.of_sub_const hX.deg
  have h2 : DegLe h.2 i := DegLe.of_sub_const hY.deg
  have G1 : Exact (psub (pmul (cs h.1) (cs h.1)) (pmul (cs h.2) (cs h.2))) (r + r) :=
    Exact.sub_low (Exact.mul hX hX) (DegLe.mul hY.deg hY.deg) (by omega)
  have L1 : DegLe (psub hn.1 h.1) (2 * r - 1) := (ha.mono (by omega)).sub (h1.mono (by omega))
  have G2 : Exact (pmul (pscale (2 * σ) (cs h.1)) (cs h.2)) (r + i) :=
    Exact.mul (Exact.scale (two_sig_ne hσ) hX) hY
  have L2 : DegLe (psub hn.2 h.2) (r + i - 1) := (hb.mono (by omega)).sub (h2.mono (by omega))
  have e : 2 * r = r + r := by omega
  refine ⟨?_, ?_⟩
  · rw [e]; exact Exact.sub_const _ (by omega) (Exact.low_sub L1 G1 (by omega))
  · exact Exact.sub_const _ (by omega) (Exact.low_sub L2 G2 (by omega))

/-- **The step when L sits on the centre line** (`L₂ − m ≡ 0`): the fold's second coordinate
vanishes, so the new L₂ is just R₂ − L₂. -/
theorem step_im0 (σ : F) {hn h : List F × List F} {r a : Nat} (hr : 1 ≤ r)
    (hX : Exact (cs h.1) r) (hY : ∀ k, coeff (cs h.2) k = 0) (ha : DegLe hn.1 a)
    (ha' : a < 2 * r) :
    Exact (cs (backP σ hn h).1) (2 * r) ∧
      ∀ k, coeff (backP σ hn h).2 k = coeff hn.2 k - coeff h.2 k := by
  have h1 : DegLe h.1 r := DegLe.of_sub_const hX.deg
  have YY : DegLe (pmul (cs h.2) (cs h.2)) 0 := fun k _ => coeff_pmul_zero _ _ hY k
  have G1 : Exact (psub (pmul (cs h.1) (cs h.1)) (pmul (cs h.2) (cs h.2))) (r + r) :=
    Exact.sub_low (Exact.mul hX hX) YY (by omega)
  have L1 : DegLe (psub hn.1 h.1) (2 * r - 1) := (ha.mono (by omega)).sub (h1.mono (by omega))
  have e : 2 * r = r + r := by omega
  refine ⟨?_, fun k => ?_⟩
  · rw [e]; exact Exact.sub_const _ (by omega) (Exact.low_sub L1 G1 (by omega))
  · simp only [backP, coeff_psub, coeff_pmul_zero_right _ _ hY k]; grind

/-- **The step from a constant L**: the fold of a constant is a constant. -/
theorem step_const (σ : F) {hn h : List F × List F} {x y z : F} (hx : IsC h.1 x) (hy : IsC h.2 y)
    (hR : Exact hn.1 1) (hz : IsC hn.2 z) :
    Exact (backP σ hn h).1 1 ∧
      IsC (backP σ hn h).2 (z - y - 2 * σ * (x - mid p) * (y - mid p)) := by
  have cx : IsC (cs h.1) (x - mid p) := hx.sub (isC_pC _)
  have cy : IsC (cs h.2) (y - mid p) := hy.sub (isC_pC _)
  refine ⟨Exact.sub_low (Exact.sub_low hR hx.deg (by omega))
    ((cx.mul cx).sub (cy.mul cy)).deg (by omega), ?_⟩
  have := (hz.sub hy).sub ((cx.scale (2 * σ)).mul cy)
  simp only [backP]
  exact this

/-! ## Constants and the centre -/

theorem two_mid : 2 * mid p = -1 := by
  have := (Modulus.good (p := p)).two_mul_half; simpa [mid] using this

theorem mid_ne : mid p ≠ 0 := by
  intro h
  have := two_mid (p := p)
  rw [h] at this
  exact Modulus.neg_one_ne_zero (p := p) (by grind)

theorem cs_const {q : List F} {c : F} (h : IsC q c) : IsC (cs q) (c - mid p) := h.sub (isC_pC _)

theorem cs_exact0 {q : List F} {c : F} (h : IsC q c) (hc : c ≠ mid p) : Exact (cs q) 0 :=
  (cs_const h).exact (fun h0 => hc (by grind))

theorem cs_zero {q : List F} {c : F} (h : IsC q c) (hc : c = mid p) : ∀ k, coeff (cs q) k = 0 :=
  IsC.allzero (by have := cs_const h; rwa [hc, show mid p - mid p = (0 : F) by grind] at this)

theorem lin_isC (a : F) : IsC [a, (0 : F)] a :=
  ⟨fun k hk => by
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    cases j with
    | zero => simp [coeff]
    | succ j => simp [coeff], by simp [coeff]⟩

/-! ## Four inverse steps along a line with b and d fixed -/

/-- The left half L = (a₀ + s δa, b₀) along the line, as polynomials in s. -/
def hL (a₀ δa b₀ : F) : List F × List F := ([a₀, δa], pC b₀)

/-- The right half R = (c₀ + s δc, d₀). -/
def hR (c₀ δc d₀ : F) : List F × List F := ([c₀, δc], pC d₀)

/-- The output's four coordinates have exact degrees d₁ > d₂ > d₃ > d₄ ≥ 1, with d₁ ≤ 16. -/
def Pattern (P : (List F × List F) × (List F × List F)) : Prop :=
  ∃ d₁ d₂ d₃ d₄ : Nat, d₂ < d₁ ∧ d₃ < d₂ ∧ d₄ < d₃ ∧ 1 ≤ d₄ ∧ d₁ ≤ 16 ∧
    Exact P.1.1 d₁ ∧ Exact P.1.2 d₂ ∧ Exact P.2.1 d₃ ∧ Exact P.2.2 d₄

theorem neg_one_sub_mid : (-1 : F) - mid p = mid p := by have := two_mid (p := p); grind

/-- **a moves** (δa ≠ 0): degrees (16, 15, 8, 7), or (16, 14, 8, 6) and (16, 12, 8, 4) when
b₀ = m, where the first fold's second coordinate vanishes. -/
theorem pattern_moving {σ₄ σ₃ σ₂ σ₁ : F} (h₄ : σ₄ = 1 ∨ σ₄ = -1) (h₃ : σ₃ = 1 ∨ σ₃ = -1)
    (h₂ : σ₂ = 1 ∨ σ₂ = -1) (h₁ : σ₁ = 1 ∨ σ₁ = -1) {a₀ δa b₀ c₀ δc d₀ : F} (hδ : δa ≠ 0) :
    Pattern (out4 σ₄ σ₃ σ₂ σ₁ (hL a₀ δa b₀) (hR c₀ δc d₀)) := by
  have X4 : Exact (cs (hL a₀ δa b₀).1) 1 := Exact.sub_const _ (Nat.le_refl 1) (exact_lin a₀ hδ)
  have dL1 : DegLe (hL a₀ δa b₀).1 1 := degLe_lin a₀ δa
  have dL2 : IsC (hL a₀ δa b₀).2 b₀ := isC_pC b₀
  have dR1 : DegLe (hR c₀ δc d₀).1 1 := degLe_lin c₀ δc
  have dR2 : IsC (hR c₀ δc d₀).2 d₀ := isC_pC d₀
  let g₃ := backP σ₄ (hR c₀ δc d₀) (hL a₀ δa b₀)
  by_cases hb : b₀ = mid p
  · obtain ⟨r3, i3⟩ := step_im0 σ₄ (hn := hR c₀ δc d₀) (h := hL a₀ δa b₀) (Nat.le_refl 1) X4
      (cs_zero dL2 hb) dR1 (by omega)
    have c3 : IsC g₃.2 (d₀ - b₀) := IsC.of_coeff dR2 dL2 i3
    let g₂ := backP σ₃ (hL a₀ δa b₀) g₃
    by_cases hd : d₀ = -1
    · obtain ⟨r2, i2⟩ := step_im0 σ₃ (hn := hL a₀ δa b₀) (h := g₃) (r := 2) (by omega) r3
        (cs_zero c3 (by rw [hb, hd, neg_one_sub_mid])) dL1 (by omega)
      have c2 : IsC g₂.2 (b₀ - (d₀ - b₀)) := IsC.of_coeff dL2 c3 i2
      have e2 : Exact (cs g₂.2) 0 := cs_exact0 c2 (by
        rw [hb, hd, neg_one_sub_mid]; intro h; exact mid_ne (p := p) (by grind))
      let g₁ := backP σ₂ g₃ g₂
      have s1 := step_rd h₂ (hn := g₃) (h := g₂) (r := 4) (i := 0) (a := 2) (b := 0) (by omega)
        (by omega) r2 e2 (DegLe.of_sub_const r3.deg) c3.deg (by omega) (by omega)
      have s0 := step_rd h₁ (hn := g₂) (h := g₁) (r := 8) (i := 4) (a := 4) (b := 0) (by omega)
        (by omega) s1.1 s1.2 (DegLe.of_sub_const r2.deg) c2.deg (by omega) (by omega)
      exact ⟨16, 12, 8, 4, by omega, by omega, by omega, by omega, by omega,
        Exact.of_sub_const (by omega) s0.1, Exact.of_sub_const (by omega) s0.2,
        Exact.of_sub_const (by omega) s1.1, Exact.of_sub_const (by omega) s1.2⟩
    · have e3 : Exact (cs g₃.2) 0 := cs_exact0 c3 (by
        rw [hb]; intro h; apply hd; have := two_mid (p := p); grind)
      have s2 := step_rd h₃ (hn := hL a₀ δa b₀) (h := g₃) (r := 2) (i := 0) (a := 1) (b := 0)
        (by omega) (by omega) r3 e3 dL1 dL2.deg (by omega) (by omega)
      let g₁ := backP σ₂ g₃ g₂
      have s1 := step_rd h₂ (hn := g₃) (h := g₂) (r := 4) (i := 2) (a := 2) (b := 0) (by omega)
        (by omega) s2.1 s2.2 (DegLe.of_sub_const r3.deg) c3.deg (by omega) (by omega)
      have s0 := step_rd h₁ (hn := g₂) (h := g₁) (r := 8) (i := 6) (a := 4) (b := 2) (by omega)
        (by omega) s1.1 s1.2 (DegLe.of_sub_const s2.1.deg) (DegLe.of_sub_const s2.2.deg)
        (by omega) (by omega)
      exact ⟨16, 14, 8, 6, by omega, by omega, by omega, by omega, by omega,
        Exact.of_sub_const (by omega) s0.1, Exact.of_sub_const (by omega) s0.2,
        Exact.of_sub_const (by omega) s1.1, Exact.of_sub_const (by omega) s1.2⟩
  · have s3 := step_rd h₄ (hn := hR c₀ δc d₀) (h := hL a₀ δa b₀) (r := 1) (i := 0) (a := 1)
      (b := 0) (Nat.le_refl 1) (by omega) X4 (cs_exact0 dL2 hb) dR1 dR2.deg (by omega) (by omega)
    let g₂ := backP σ₃ (hL a₀ δa b₀) g₃
    have s2 := step_rd h₃ (hn := hL a₀ δa b₀) (h := g₃) (r := 2) (i := 1) (a := 1) (b := 0)
      (by omega) (by omega) s3.1 s3.2 dL1 dL2.deg (by omega) (by omega)
    let g₁ := backP σ₂ g₃ g₂
    have s1 := step_rd h₂ (hn := g₃) (h := g₂) (r := 4) (i := 3) (a := 2) (b := 1) (by omega)
      (by omega) s2.1 s2.2 (DegLe.of_sub_const s3.1.deg) (DegLe.of_sub_const s3.2.deg)
      (by omega) (by omega)
    have s0 := step_rd h₁ (hn := g₂) (h := g₁) (r := 8) (i := 7) (a := 4) (b := 3) (by omega)
      (by omega) s1.1 s1.2 (DegLe.of_sub_const s2.1.deg) (DegLe.of_sub_const s2.2.deg)
      (by omega) (by omega)
    exact ⟨16, 15, 8, 7, by omega, by omega, by omega, by omega, by omega,
      Exact.of_sub_const (by omega) s0.1, Exact.of_sub_const (by omega) s0.2,
      Exact.of_sub_const (by omega) s1.1, Exact.of_sub_const (by omega) s1.2⟩

/-- **Only c moves** (δa = 0, b₀ = d₀ = 0): degrees (8, 7, 4, 3), or (8, 6, 4, 2) when the
second fold reads the centre line. -/
theorem pattern_still {σ₄ σ₃ σ₂ σ₁ : F} (h₃ : σ₃ = 1 ∨ σ₃ = -1) (h₂ : σ₂ = 1 ∨ σ₂ = -1)
    (h₁ : σ₁ = 1 ∨ σ₁ = -1) {a₀ c₀ δc : F} (hδ : δc ≠ 0) :
    Pattern (out4 σ₄ σ₃ σ₂ σ₁ (hL a₀ 0 0) (hR c₀ δc 0)) := by
  have dL1 : IsC (hL a₀ 0 0).1 a₀ := lin_isC a₀
  have dL2 : IsC (hL a₀ 0 0).2 0 := isC_pC 0
  obtain ⟨r3, c3⟩ := step_const σ₄ (hn := hR c₀ δc 0) (h := hL a₀ 0 0) dL1 dL2
    (exact_lin c₀ hδ) (isC_pC 0)
  let g₃ := backP σ₄ (hR c₀ δc 0) (hL a₀ 0 0)
  have X3 : Exact (cs g₃.1) 1 := Exact.sub_const _ (Nat.le_refl 1) r3
  let g₂ := backP σ₃ (hL a₀ 0 0) g₃
  by_cases hv : (0 : F) - 0 - 2 * σ₄ * (a₀ - mid p) * (0 - mid p) = mid p
  · obtain ⟨r2, i2⟩ := step_im0 σ₃ (hn := hL a₀ 0 0) (h := g₃) (r := 1) (Nat.le_refl 1) X3
      (cs_zero c3 hv) dL1.deg (by omega)
    have c2 := IsC.of_coeff dL2 c3 i2
    have e2 : Exact (cs g₂.2) 0 := cs_exact0 c2 (by
      rw [hv]; intro h; have := two_mid (p := p); exact Modulus.neg_one_ne_zero (p := p) (by grind))
    let g₁ := backP σ₂ g₃ g₂
    have s1 := step_rd h₂ (hn := g₃) (h := g₂) (r := 2) (i := 0) (a := 1) (b := 0) (by omega)
      (by omega) r2 e2 r3.deg c3.deg (by omega) (by omega)
    have s0 := step_rd h₁ (hn := g₂) (h := g₁) (r := 4) (i := 2) (a := 2) (b := 0) (by omega)
      (by omega) s1.1 s1.2 (DegLe.of_sub_const r2.deg) c2.deg (by omega) (by omega)
    exact ⟨8, 6, 4, 2, by omega, by omega, by omega, by omega, by omega,
      Exact.of_sub_const (by omega) s0.1, Exact.of_sub_const (by omega) s0.2,
      Exact.of_sub_const (by omega) s1.1, Exact.of_sub_const (by omega) s1.2⟩
  · have s2 := step_rd h₃ (hn := hL a₀ 0 0) (h := g₃) (r := 1) (i := 0) (a := 0) (b := 0)
      (Nat.le_refl 1) (by omega) X3 (cs_exact0 c3 hv) dL1.deg dL2.deg (by omega) (by omega)
    let g₁ := backP σ₂ g₃ g₂
    have s1 := step_rd h₂ (hn := g₃) (h := g₂) (r := 2) (i := 1) (a := 1) (b := 0) (by omega)
      (by omega) s2.1 s2.2 r3.deg c3.deg (by omega) (by omega)
    have s0 := step_rd h₁ (hn := g₂) (h := g₁) (r := 4) (i := 3) (a := 2) (b := 1) (by omega)
      (by omega) s1.1 s1.2 (DegLe.of_sub_const s2.1.deg) (DegLe.of_sub_const s2.2.deg)
      (by omega) (by omega)
    exact ⟨8, 7, 4, 3, by omega, by omega, by omega, by omega, by omega,
      Exact.of_sub_const (by omega) s0.1, Exact.of_sub_const (by omega) s0.2,
      Exact.of_sub_const (by omega) s1.1, Exact.of_sub_const (by omega) s1.2⟩

/-! ## No hyperplane holds such a line's preimage -/

theorem state_eq (a₀ δa b₀ c₀ δc d₀ t : F) :
    (⟨a₀ + t * δa, b₀, c₀ + t * δc, d₀⟩ : St p) =
      ⟨peval (hL a₀ δa b₀).1 t, peval (hL a₀ δa b₀).2 t, peval (hR c₀ δc d₀).1 t,
        peval (hR c₀ δc d₀).2 t⟩ := by
  simp only [hL, hR, peval_lin, peval_pC]

/-- **(H\*).**  Take a line of states along which b and d stay fixed, either with a moving or
with only c moving and b = d = 0.  Four inverse Feistel steps do not map it into any
hyperplane η · x = e, once p > 256. -/
theorem hstar (hp : 256 < p) {η : St p} (hη : NZ η) {e a₀ δa b₀ c₀ δc d₀ : F}
    (hcase : δa ≠ 0 ∨ (δa = 0 ∧ δc ≠ 0 ∧ b₀ = 0 ∧ d₀ = 0))
    (h : ∀ t, dot η (feistel4Inv ⟨a₀ + t * δa, b₀, c₀ + t * δc, d₀⟩) = e) : False := by
  let Q : F → F → F → F → List F := fun σ₄ σ₃ σ₂ σ₁ =>
    lin4 η.a η.b η.c η.d e (out4 σ₄ σ₃ σ₂ σ₁ (hL a₀ δa b₀) (hR c₀ δc d₀)).1.1
      (out4 σ₄ σ₃ σ₂ σ₁ (hL a₀ δa b₀) (hR c₀ δc d₀)).1.2
      (out4 σ₄ σ₃ σ₂ σ₁ (hL a₀ δa b₀) (hR c₀ δc d₀)).2.1
      (out4 σ₄ σ₃ σ₂ σ₁ (hL a₀ δa b₀) (hR c₀ δc d₀)).2.2
  have hQ : ∀ σ₄ σ₃ σ₂ σ₁ : F, (σ₄ = 1 ∨ σ₄ = -1) → (σ₃ = 1 ∨ σ₃ = -1) →
      (σ₂ = 1 ∨ σ₂ = -1) → (σ₁ = 1 ∨ σ₁ = -1) → ∃ d, d ≤ 16 ∧ Exact (Q σ₄ σ₃ σ₂ σ₁) d := by
    intro σ₄ σ₃ σ₂ σ₁ h₄ h₃ h₂ h₁
    have hpat : Pattern (out4 σ₄ σ₃ σ₂ σ₁ (hL a₀ δa b₀) (hR c₀ δc d₀)) := by
      rcases hcase with hδ | ⟨rfl, hδc, rfl, rfl⟩
      · exact pattern_moving h₄ h₃ h₂ h₁ hδ
      · exact pattern_still h₃ h₂ h₁ hδc
    obtain ⟨d₁, d₂, d₃, d₄, h12, h23, h34, h4, h16, e1, e2, e3, e4⟩ := hpat
    obtain ⟨d, _, hd, hx⟩ := lin4_exact e1 e2 e3 e4 h12 h23 h34 h4 hη
    exact ⟨d, by omega, hx⟩
  let T := both (fun σ₄ => both (fun σ₃ => both (fun σ₂ => both (fun σ₁ => Q σ₄ σ₃ σ₂ σ₁))))
  obtain ⟨D, hD, hT⟩ : ∃ D, D ≤ 2 * (2 * (2 * (2 * 16))) ∧ Exact T D :=
    Exact.both (fun σ₄ h₄ => Exact.both (fun σ₃ h₃ => Exact.both (fun σ₂ h₂ =>
      Exact.both (fun σ₁ h₁ => hQ σ₄ σ₃ σ₂ σ₁ h₄ h₃ h₂ h₁))))
  have hz : ∀ t, peval T t = 0 := by
    intro t
    obtain ⟨σ₄, σ₃, σ₂, σ₁, h₄, h₃, h₂, h₁, hev⟩ := out4_eval (hL a₀ δa b₀) (hR c₀ δc d₀) t
    have hq : peval (Q σ₄ σ₃ σ₂ σ₁) t = 0 := by
      have ht := h t
      rw [state_eq, hev] at ht
      simp only [Q, peval_lin4]
      simp only [dot] at ht
      grind
    exact peval_both_zero h₄ (peval_both_zero h₃ (peval_both_zero h₂ (peval_both_zero h₁ hq)))
  have := hT.p_le hz
  omega

/-! ## The slices: where the inverse cross-mix needs no XOR -/

/-- The four XOR facts behind the slices.  The repaired XOR, with masks `744·d` and `168·b′`,
has them because x ⊕ x = 0, x ⊕ 0 = x and 0 ⊕ X = X (`slices_key127`). -/
structure Slices (K : Key p) : Prop where
  xd_self : ∀ b, K.xd b (b * 168) = 0
  xb_zero_mask : ∀ b, K.xb 0 b = b
  xd_zero_mask : ∀ d, K.xd 0 d = d
  xb_zero : ∀ d, K.xb d 0 = d * 744

/-- The point of H₂ = {d′ = 168 b′} that the inverse cross-mix sends to (ya, yb, yc, 0). -/
def lift2 (ya yb yc : F) : St p :=
  ⟨ya + yc * 196883 + (bsFold yb 0).1, yb,
    yc + (ya + yc * 196883 + (bsFold yb 0).1) * 143 + (bsFold yb 0).2, yb * 168⟩

/-- The point of H₁ = {b′ = 0} that the inverse cross-mix sends to (ya, 744 d, yc, d). -/
def lift1 (ya yc d : F) : St p :=
  ⟨ya + yc * 196883 + (bsFold (d * 744) d).1, 0,
    yc + (ya + yc * 196883 + (bsFold (d * 744) d).1) * 143 + (bsFold (d * 744) d).2, d⟩

theorem cmi_lift2 {K : Key p} (hX : Slices K) (ya yb yc : F) :
    crossMixInv K (lift2 ya yb yc) = ⟨ya, yb, yc, 0⟩ := by
  simp only [crossMixInv, lift2, hX.xd_self, hX.xb_zero_mask, St.mk.injEq]
  refine ⟨?_, trivial, ?_, trivial⟩ <;> grind

theorem cmi_lift1 {K : Key p} (hX : Slices K) (ya yc d : F) :
    crossMixInv K (lift1 ya yc d) = ⟨ya, d * 744, yc, d⟩ := by
  simp only [crossMixInv, lift1, hX.xd_zero_mask, hX.xb_zero, St.mk.injEq]
  refine ⟨?_, trivial, ?_, trivial⟩ <;> grind

theorem dot_lift2 (lam : St p) (ya yb yc : F) :
    dot lam (lift2 ya yb yc) = (lam.a + lam.c * 143) * ya +
      ((lam.a + lam.c * 143) * 196883 + lam.c) * yc +
      ((lam.a + lam.c * 143) * (bsFold yb 0).1 + lam.c * (bsFold yb 0).2 +
        (lam.b + lam.d * 168) * yb) := by
  simp only [dot, lift2]; grind

theorem dot_lift1 (lam : St p) (ya yc d : F) :
    dot lam (lift1 ya yc d) = (lam.a + lam.c * 143) * ya +
      ((lam.a + lam.c * 143) * 196883 + lam.c) * yc +
      ((lam.a + lam.c * 143) * (bsFold (d * 744) d).1 + lam.c * (bsFold (d * 744) d).2 +
        lam.d * d) := by
  simp only [dot, lift1]; grind

/-- **The XOR-free core.**  No hyperplane W has its whole preimage under the cross-mix and four
Feistel steps inside a hyperplane, for any key with the slice facts, once p > 256. -/
theorem core_no_hyperplane (hp : 256 < p) {K : Key p} (hX : Slices K) {η lam : St p}
    {e κ : F} (hη : NZ η) (hlam : NZ lam)
    (h : ∀ z, dot lam z = κ → dot η (feistel4Inv (crossMixInv K z)) = e) : False := by
  -- the coefficients of ya and yc along H₂ and H₁
  let A := lam.a + lam.c * 143
  let C := A * 196883 + lam.c
  by_cases hAC : A = 0 ∧ C = 0
  · have hla : lam.a = 0 ∧ lam.c = 0 := by
      obtain ⟨h1, h2⟩ := hAC
      have hc : lam.c = 0 := by simp only [C, h1] at h2; grind
      exact ⟨by simp only [A, hc] at h1; grind, hc⟩
    by_cases hB : lam.b + lam.d * 168 = 0
    · -- W is a translate of H₂
      have hd : lam.d ≠ 0 := fun hd => hlam ⟨hla.1, by rw [hd] at hB; grind, hla.2, hd⟩
      by_cases hκ : κ = 0
      · -- W = H₂: every point of H₂ is in W
        apply hstar hp hη (e := e) (a₀ := 0) (δa := 1) (b₀ := 0) (c₀ := 0) (δc := 0) (d₀ := 0)
          (Or.inl (Modulus.one_ne_zero (p := p)))
        intro t
        rw [← cmi_lift2 hX]
        apply h
        rw [dot_lift2]; simp only [hla.1, hla.2, hB, hκ]; grind
      · -- W misses H₂: use H₁, where d′ is fixed
        obtain ⟨d₀, hd₀⟩ := solve hd κ
        apply hstar hp hη (e := e) (a₀ := 0) (δa := 1) (b₀ := d₀ * 744) (c₀ := 0) (δc := 0)
          (d₀ := d₀) (Or.inl (Modulus.one_ne_zero (p := p)))
        intro t
        rw [← cmi_lift1 hX]
        apply h
        rw [dot_lift1]; simp only [hla.1, hla.2]; grind
    · -- W ∩ H₂ fixes b′
      obtain ⟨b₀, hb₀⟩ := solve hB κ
      apply hstar hp hη (e := e) (a₀ := 0) (δa := 1) (b₀ := b₀) (c₀ := 0) (δc := 0) (d₀ := 0)
        (Or.inl (Modulus.one_ne_zero (p := p)))
      intro t
      rw [← cmi_lift2 hX]
      apply h
      rw [dot_lift2]; simp only [hla.1, hla.2]; grind
  · -- W ∩ H₂ ∩ {b′ = 0} is a line of the (a, c) plane
    let κ₀ := κ - (A * (bsFold 0 0).1 + lam.c * (bsFold 0 0).2 + (lam.b + lam.d * 168) * 0)
    obtain ⟨ya, yc, hy⟩ : ∃ ya yc : F, A * ya + C * yc = κ₀ := by
      by_cases hA : A = 0
      · have hC : C ≠ 0 := fun hC => hAC ⟨hA, hC⟩
        obtain ⟨yc, hyc⟩ := solve hC κ₀
        exact ⟨0, yc, by rw [hA]; grind⟩
      · obtain ⟨ya, hya⟩ := solve hA κ₀
        exact ⟨ya, 0, by grind⟩
    have hcase : C ≠ 0 ∨ (C = 0 ∧ -A ≠ 0 ∧ (0 : F) = 0 ∧ (0 : F) = 0) := by
      by_cases hC : C = 0
      · refine Or.inr ⟨hC, fun h0 => hAC ⟨by grind, hC⟩, rfl, rfl⟩
      · exact Or.inl hC
    apply hstar hp hη (e := e) (a₀ := ya) (δa := C) (b₀ := 0) (c₀ := yc) (δc := -A) (d₀ := 0) hcase
    intro t
    rw [← cmi_lift2 hX]
    apply h
    rw [dot_lift2]
    show A * (ya + t * C) + C * (yc + t * -A) + _ = κ
    simp only [κ₀] at hy
    grind

/-! ## The round -/

/-- `η` read through the SL(2) step by `N`: `dot η (sl2Step N x) = dot (ηThrough η N) x`. -/
def ηThrough (η : St p) (N : Mat p) : St p :=
  ⟨η.a * N.m00 + η.b * N.m01, η.a * N.m10 + η.b * N.m11, η.c * N.m00 + η.d * N.m01,
    η.c * N.m10 + η.d * N.m11⟩

theorem dot_sl2 (η : St p) (N : Mat p) (x : St p) :
    dot η (sl2Step N x) = dot (ηThrough η N) x := by
  simp only [dot, sl2Step, ηThrough]; grind

theorem nz_through {η : St p} (hη : NZ η) {M : Mat p} (hM : M.det = 1) : NZ (ηThrough η M.adj) := by
  intro ⟨h1, h2, h3, h4⟩
  apply hη
  simp only [ηThrough, Mat.adj] at h1 h2 h3 h4
  simp only [Mat.det] at hM
  refine ⟨?_, ?_, ?_, ?_⟩
  · have : η.a = η.a * (M.m00 * M.m11 - M.m01 * M.m10) := by rw [hM]; grind
    rw [this]; grind
  · have : η.b = η.b * (M.m00 * M.m11 - M.m01 * M.m10) := by rw [hM]; grind
    rw [this]; grind
  · have : η.c = η.c * (M.m00 * M.m11 - M.m01 * M.m10) := by rw [hM]; grind
    rw [this]; grind
  · have : η.d = η.d * (M.m00 * M.m11 - M.m01 * M.m10) := by rw [hM]; grind
    rw [this]; grind

/-- **Theorem K (hyperplanes).**  For every prime p ≡ 3 (mod 4) with p > 256 and every valid key
whose XOR steps have the slice facts, no round has the whole preimage of a hyperplane inside a
hyperplane.  Since the round is a bijection, it maps no hyperplane onto a hyperplane. -/
theorem round_no_hyperplane (hp : 256 < p) {K : Key p} (hK : K.Valid) (hX : Slices K)
    {η lam : St p} {e κ : F} (hη : NZ η) (hlam : NZ lam)
    (h : ∀ x, dot lam (round K x) = κ → dot η x = e) : False := by
  have hra : K.ra ≠ 0 := hK.toLin.ra_ne_zero
  have hrd : K.rd ≠ 0 := fun h0 => by
    have := hK.rot; rw [h0] at this; exact Modulus.one_ne_zero (p := p) (by grind)
  let lam' : St p := ⟨lam.a * K.ra, lam.b, lam.c, lam.d * K.rd⟩
  have hlam' : NZ lam' := by
    intro ⟨h1, h2, h3, h4⟩
    exact hlam ⟨(Modulus.good (p := p)).dom _ _ h1 |>.resolve_right hra, h2, h3,
      (Modulus.good (p := p)).dom _ _ h4 |>.resolve_right hrd⟩
  apply core_no_hyperplane hp hX (nz_through hη hK.det) hlam' (e := e) (κ := κ)
  intro z hz
  have hround : round K (sl2Step K.M.adj (feistel4Inv (crossMixInv K z))) = rotStep K z := by
    have := round_right_inv hK (rotStep K z)
    simp only [roundInv, rotStep_left_inv hK.rot] at this
    exact this
  have := h (sl2Step K.M.adj (feistel4Inv (crossMixInv K z))) (by
    rw [hround]; simp only [dot, rotStep] at hz ⊢; grind)
  rwa [dot_sl2] at this

/-! ## MonsterHash v1.0 -/

theorem slices_key127 (rk s : Nat) : Slices (Instances.key127 rk s) where
  xd_self b := by
    show Instances.xorR127 ((b.val * 168) % P127) (b * 168) = 0
    have hv : (b * 168 : Fin P127).val = (b.val * 168) % P127 := by
      rw [Fin.val_mul]; rfl
    simp only [Instances.xorR127, xorRepair, hv, Nat.xor_self,
      show ¬((0 : Nat) = P127) by decide, ite_false]
    rfl
  xb_zero_mask b := by
    show Instances.xorR127 (((0 : Fin P127).val * 744) % P127) b = b
    have hb : b.val ≠ P127 := Nat.ne_of_lt b.isLt
    simp only [Instances.xorR127, xorRepair, Fin.val_zero, Nat.zero_mul, Nat.zero_mod,
      Nat.xor_zero, hb, ite_false, ofNat_val]
  xd_zero_mask d := by
    show Instances.xorR127 (((0 : Fin P127).val * 168) % P127) d = d
    have hd : d.val ≠ P127 := Nat.ne_of_lt d.isLt
    simp only [Instances.xorR127, xorRepair, Fin.val_zero, Nat.zero_mul, Nat.zero_mod,
      Nat.xor_zero, hd, ite_false, ofNat_val]
  xb_zero d := by
    show Instances.xorR127 ((d.val * 744) % P127) 0 = d * 744
    have hX : (d.val * 744) % P127 ≠ P127 := Nat.ne_of_lt (Nat.mod_lt _ (by decide))
    simp only [Instances.xorR127, xorRepair, Fin.val_zero, Nat.zero_xor, hX, ite_false]
    apply Fin.ext
    rw [Fin.val_ofNat, Fin.val_mul, Nat.mod_mod]
    rfl

/-- **Theorem K for MonsterHash v1.0.**  No round of the v1.0 permutation maps a hyperplane
onto a hyperplane: the preimage of a hyperplane is never inside a hyperplane. -/
theorem v10_round_no_hyperplane (i : Nat) {η lam : St P127} {e κ : Fin P127} (hη : NZ η)
    (hlam : NZ lam) (h : ∀ x, dot lam (round (V10.key i) x) = κ → dot η x = e) : False :=
  round_no_hyperplane (by decide) (V10.key_valid i) (slices_key127 _ _) hη hlam h

end MonsterHash.Shape
