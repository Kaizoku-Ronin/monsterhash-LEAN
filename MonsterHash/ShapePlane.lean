/-
Theorem K, planes: no plane survives a whole round, through the XOR.

As for hyperplanes (`ShapeRound.lean`), only the slices H₂ = {d′ = 168·b′} and H₁ = {b′ = 0} of
the cross-mix's output are used, where the inverse cross-mix needs no XOR.  If a round mapped a
plane V onto a plane W, then W ∩ H₂ or W ∩ H₁ contains a line, or W fixes (b′, d′); and four
inverse Feistel steps would map that line, after the inverse cross-mix, into V.  They do not:

* a line of H₂ along which b′ moves, or a line of H₁ along which d′ moves, becomes a curve of
  degree 2 before the Feistel steps, and its image has coordinates of exact degrees
  (32, 31, 16, 15) (`pattern_H2`, `pattern_H1`, then `lifted2`, `lifted1`).  On H₁ the top
  coefficient is κ·Ud² with κ = 2·196883·744·σ − 744² + 1 ∈ {292408369, −293515439}, so the
  proof needs p > 2³⁰;
* along a line with b and d fixed, the degrees of `ShapeRound.lean` apply (`hline`), except on
  the exceptional lines (`Exceptional`: b = −1, only c moving), whose image lies in the
  hyperplane x.d = 0.  `ExcOK p` says they lie in no plane; for 2¹²⁷ − 1 there are two
  (d = 0, a ∈ {1, −2}) and the kernel checks four points of each (`excOK_127`).

`core_no_plane` assembles the cases; `round_no_plane` adds the rotation and the SL₂ step for
every prime p ≡ 3 (mod 4) above 2³⁰ with `ExcOK p`; `v10_round_no_plane` applies it to v1.0.
-/
import MonsterHash.ShapeRound
import MonsterHash.ShapeExact

namespace MonsterHash.Shape
open MonsterHash MonsterHash.Fold MonsterHash.Round MonsterHash.Poly MonsterHash.PolyAlg

set_option linter.unusedSectionVars false

variable {p : Nat} [NeZero p] [Modulus p]
local notation "F" => Fin p

/-! ## Four inverse steps, with the first sign read off the start -/

theorem out4_eval_sig (h₄ h₅ : List F × List F) (t : F) :
    ∃ σ₃ σ₂ σ₁ : F, (σ₃ = 1 ∨ σ₃ = -1) ∧ (σ₂ = 1 ∨ σ₂ = -1) ∧ (σ₁ = 1 ∨ σ₁ = -1) ∧
      feistel4Inv ⟨peval h₄.1 t, peval h₄.2 t, peval h₅.1 t, peval h₅.2 t⟩ =
        ⟨peval (out4 (sig (peval h₄.1 t, peval h₄.2 t)) σ₃ σ₂ σ₁ h₄ h₅).1.1 t,
          peval (out4 (sig (peval h₄.1 t, peval h₄.2 t)) σ₃ σ₂ σ₁ h₄ h₅).1.2 t,
          peval (out4 (sig (peval h₄.1 t, peval h₄.2 t)) σ₃ σ₂ σ₁ h₄ h₅).2.1 t,
          peval (out4 (sig (peval h₄.1 t, peval h₄.2 t)) σ₃ σ₂ σ₁ h₄ h₅).2.2 t⟩ := by
  let σ₄ := sig (peval h₄.1 t, peval h₄.2 t)
  let h₃ := backP σ₄ h₅ h₄
  let σ₃ := sig (peval h₃.1 t, peval h₃.2 t)
  let h₂ := backP σ₃ h₄ h₃
  let σ₂ := sig (peval h₂.1 t, peval h₂.2 t)
  let h₁ := backP σ₂ h₃ h₂
  let σ₁ := sig (peval h₁.1 t, peval h₁.2 t)
  refine ⟨σ₃, σ₂, σ₁, sig_cases _, sig_cases _, sig_cases _, ?_⟩
  simp only [feistel4Inv]
  rw [back_eval h₅ h₄ t, back_eval h₄ h₃ t, back_eval h₃ h₂ t, back_eval h₂ h₁ t]
  rfl

/-! ## Only c moving, for any b and d -/

/-- The value of R₂ − L₂ − G₂ in the first inverse step from the constant L = (a₀, b₀). -/
def v3 (σ a₀ b₀ d₀ : F) : F := d₀ - b₀ - 2 * σ * (a₀ - mid p) * (b₀ - mid p)

/-- **Only c moves**, any b₀ and d₀: degrees (8, 7, 4, 3) or (8, 6, 4, 2), unless b₀ = −1 and
the second fold reads the centre line. -/
theorem pattern_still' {σ₄ σ₃ σ₂ σ₁ : F} (h₃ : σ₃ = 1 ∨ σ₃ = -1) (h₂ : σ₂ = 1 ∨ σ₂ = -1)
    (h₁ : σ₁ = 1 ∨ σ₁ = -1) {a₀ b₀ c₀ δc d₀ : F} (hδ : δc ≠ 0)
    (hx : ¬(b₀ = -1 ∧ v3 σ₄ a₀ b₀ d₀ = mid p)) :
    Pattern (out4 σ₄ σ₃ σ₂ σ₁ (hL a₀ 0 b₀) (hR c₀ δc d₀)) := by
  have dL1 : IsC (hL a₀ 0 b₀).1 a₀ := lin_isC a₀
  have dL2 : IsC (hL a₀ 0 b₀).2 b₀ := isC_pC b₀
  obtain ⟨r3, c3⟩ := step_const σ₄ (hn := hR c₀ δc d₀) (h := hL a₀ 0 b₀) dL1 dL2
    (exact_lin c₀ hδ) (isC_pC d₀)
  let g₃ := backP σ₄ (hR c₀ δc d₀) (hL a₀ 0 b₀)
  have X3 : Exact (cs g₃.1) 1 := Exact.sub_const _ (Nat.le_refl 1) r3
  let g₂ := backP σ₃ (hL a₀ 0 b₀) g₃
  by_cases hv : d₀ - b₀ - 2 * σ₄ * (a₀ - mid p) * (b₀ - mid p) = mid p
  · have hb : b₀ ≠ -1 := fun hb => hx ⟨hb, hv⟩
    obtain ⟨r2, i2⟩ := step_im0 σ₃ (hn := hL a₀ 0 b₀) (h := g₃) (r := 1) (Nat.le_refl 1) X3
      (cs_zero c3 hv) dL1.deg (by omega)
    have c2 := IsC.of_coeff dL2 c3 i2
    have e2 : Exact (cs g₂.2) 0 := cs_exact0 c2 (by
      rw [hv]; intro h; apply hb; have := two_mid (p := p); grind)
    let g₁ := backP σ₂ g₃ g₂
    have s1 := step_rd h₂ (hn := g₃) (h := g₂) (r := 2) (i := 0) (a := 1) (b := 0) (by omega)
      (by omega) r2 e2 r3.deg c3.deg (by omega) (by omega)
    have s0 := step_rd h₁ (hn := g₂) (h := g₁) (r := 4) (i := 2) (a := 2) (b := 0) (by omega)
      (by omega) s1.1 s1.2 (DegLe.of_sub_const r2.deg) c2.deg (by omega) (by omega)
    exact ⟨8, 6, 4, 2, by omega, by omega, by omega, by omega, by omega,
      Exact.of_sub_const (by omega) s0.1, Exact.of_sub_const (by omega) s0.2,
      Exact.of_sub_const (by omega) s1.1, Exact.of_sub_const (by omega) s1.2⟩
  · have s2 := step_rd h₃ (hn := hL a₀ 0 b₀) (h := g₃) (r := 1) (i := 0) (a := 0) (b := 0)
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

/-- The exceptional lines: b = −1, only c moving, and the second fold on the centre line. -/
def Exceptional (a₀ b₀ d₀ : F) : Prop := b₀ = -1 ∧ v3 (sig (a₀, b₀)) a₀ b₀ d₀ = mid p

/-- **Lines with b and d fixed.**  Four inverse Feistel steps map no such line into a
hyperplane, unless it is exceptional. -/
theorem hline (hp : 256 < p) {η : St p} (hη : NZ η) {e a₀ δa b₀ c₀ δc d₀ : F}
    (hcase : δa ≠ 0 ∨ (δa = 0 ∧ δc ≠ 0 ∧ ¬Exceptional a₀ b₀ d₀))
    (h : ∀ t, dot η (feistel4Inv ⟨a₀ + t * δa, b₀, c₀ + t * δc, d₀⟩) = e) : False := by
  rcases hcase with hδ | ⟨rfl, hδc, hx⟩
  · exact hstar hp hη (Or.inl hδ) h
  let σ₄ := sig (a₀, b₀)
  let Q : F → F → F → List F := fun σ₃ σ₂ σ₁ =>
    lin4 η.a η.b η.c η.d e (out4 σ₄ σ₃ σ₂ σ₁ (hL a₀ 0 b₀) (hR c₀ δc d₀)).1.1
      (out4 σ₄ σ₃ σ₂ σ₁ (hL a₀ 0 b₀) (hR c₀ δc d₀)).1.2
      (out4 σ₄ σ₃ σ₂ σ₁ (hL a₀ 0 b₀) (hR c₀ δc d₀)).2.1
      (out4 σ₄ σ₃ σ₂ σ₁ (hL a₀ 0 b₀) (hR c₀ δc d₀)).2.2
  have hQ : ∀ σ₃ σ₂ σ₁ : F, (σ₃ = 1 ∨ σ₃ = -1) → (σ₂ = 1 ∨ σ₂ = -1) → (σ₁ = 1 ∨ σ₁ = -1) →
      ∃ d, d ≤ 16 ∧ Exact (Q σ₃ σ₂ σ₁) d := by
    intro σ₃ σ₂ σ₁ h₃ h₂ h₁
    obtain ⟨d₁, d₂, d₃, d₄, h12, h23, h34, h4, h16, e1, e2, e3, e4⟩ :=
      pattern_still' (σ₄ := σ₄) h₃ h₂ h₁ hδc (a₀ := a₀) (b₀ := b₀) (c₀ := c₀) (d₀ := d₀) hx
    obtain ⟨d, _, hd, hq⟩ := lin4_exact e1 e2 e3 e4 h12 h23 h34 h4 hη
    exact ⟨d, by omega, hq⟩
  let T := both (fun σ₃ => both (fun σ₂ => both (fun σ₁ => Q σ₃ σ₂ σ₁)))
  obtain ⟨D, hD, hT⟩ : ∃ D, D ≤ 2 * (2 * (2 * 16)) ∧ Exact T D :=
    Exact.both (fun σ₃ h₃ => Exact.both (fun σ₂ h₂ => Exact.both (fun σ₁ h₁ =>
      hQ σ₃ σ₂ σ₁ h₃ h₂ h₁)))
  have hz : ∀ t, peval T t = 0 := by
    intro t
    obtain ⟨σ₃, σ₂, σ₁, h₃, h₂, h₁, hev⟩ := out4_eval_sig (hL a₀ 0 b₀) (hR c₀ δc d₀) t
    have hs : sig (peval (hL a₀ 0 b₀).1 t, peval (hL a₀ 0 b₀).2 t) = σ₄ := by
      simp only [σ₄, hL, peval_lin, peval_pC]; congr 2; grind
    rw [hs] at hev
    have hq : peval (Q σ₃ σ₂ σ₁) t = 0 := by
      have ht := h t
      rw [state_eq, hev] at ht
      simp only [Q, peval_lin4]
      simp only [dot] at ht
      grind
    exact peval_both_zero h₃ (peval_both_zero h₂ (peval_both_zero h₁ hq))
  have := hT.p_le hz
  omega


/-! ## Lines of the slices along which b′ or d′ moves -/

/-- Exact degrees d₁ > d₂ > d₃ > d₄ ≥ 1 with d₁ ≤ N. -/
def PatternN (N : Nat) (P : (List F × List F) × (List F × List F)) : Prop :=
  ∃ d₁ d₂ d₃ d₄ : Nat, d₂ < d₁ ∧ d₃ < d₂ ∧ d₄ < d₃ ∧ 1 ≤ d₄ ∧ d₁ ≤ N ∧
    Exact P.1.1 d₁ ∧ Exact P.1.2 d₂ ∧ Exact P.2.1 d₃ ∧ Exact P.2.2 d₄

/-- From L − m of exact degrees (2, 1), with R of degrees at most (2, 1): degrees
(32, 31, 16, 15) after four inverse steps. -/
theorem pattern_lifted {σ₄ σ₃ σ₂ σ₁ : F} (h₄ : σ₄ = 1 ∨ σ₄ = -1) (h₃ : σ₃ = 1 ∨ σ₃ = -1)
    (h₂ : σ₂ = 1 ∨ σ₂ = -1) (h₁ : σ₁ = 1 ∨ σ₁ = -1) {L R : List F × List F}
    (hL1 : Exact (cs L.1) 2) (hL2 : Exact (cs L.2) 1) (hR1 : DegLe R.1 2) (hR2 : DegLe R.2 1) :
    PatternN 32 (out4 σ₄ σ₃ σ₂ σ₁ L R) := by
  let g₃ := backP σ₄ R L
  have s3 := step_rd h₄ (hn := R) (h := L) (r := 2) (i := 1) (a := 2) (b := 1) (by omega)
    (by omega) hL1 hL2 hR1 hR2 (by omega) (by omega)
  let g₂ := backP σ₃ L g₃
  have s2 := step_rd h₃ (hn := L) (h := g₃) (r := 4) (i := 3) (a := 2) (b := 1) (by omega)
    (by omega) s3.1 s3.2 (DegLe.of_sub_const hL1.deg) (DegLe.of_sub_const hL2.deg)
    (by omega) (by omega)
  let g₁ := backP σ₂ g₃ g₂
  have s1 := step_rd h₂ (hn := g₃) (h := g₂) (r := 8) (i := 7) (a := 4) (b := 3) (by omega)
    (by omega) s2.1 s2.2 (DegLe.of_sub_const s3.1.deg) (DegLe.of_sub_const s3.2.deg)
    (by omega) (by omega)
  have s0 := step_rd h₁ (hn := g₂) (h := g₁) (r := 16) (i := 15) (a := 8) (b := 7) (by omega)
    (by omega) s1.1 s1.2 (DegLe.of_sub_const s2.1.deg) (DegLe.of_sub_const s2.2.deg)
    (by omega) (by omega)
  exact ⟨32, 31, 16, 15, by omega, by omega, by omega, by omega, by omega,
    Exact.of_sub_const (by omega) s0.1, Exact.of_sub_const (by omega) s0.2,
    Exact.of_sub_const (by omega) s1.1, Exact.of_sub_const (by omega) s1.2⟩

theorem coeff_lin_one (a d : F) : coeff [a, d] 1 = d := by simp [coeff]

theorem coeff_lin_two (a d : F) : coeff [a, d] 2 = 0 := by simp [coeff]

/-! ### H₂: b′ moves -/

/-- The inverse cross-mix along the line (A₀ + τUa, B₀ + τUb, C₀ + τUc) of H₂, with the slice
fold's sign fixed to σ₀: the left half (a, b) and the right half (c, 0). -/
def f1H2 (B₀ Ub : F) : List F :=
  padd (psub (pmul (cs [B₀, Ub]) (cs [B₀, Ub])) (pC (ctr 0 * ctr 0))) [B₀, Ub]
def cH2 (σ₀ A₀ B₀ C₀ Ua Ub Uc : F) : List F :=
  psub (psub [C₀, Uc] (pscale 143 [A₀, Ua])) (pscale (2 * σ₀ * ctr 0) (cs [B₀, Ub]))
def LH2 (σ₀ A₀ B₀ C₀ Ua Ub Uc : F) : List F × List F :=
  (psub (psub [A₀, Ua] (pscale 196883 (cH2 σ₀ A₀ B₀ C₀ Ua Ub Uc))) (f1H2 B₀ Ub), [B₀, Ub])
def RH2 (σ₀ A₀ B₀ C₀ Ua Ub Uc : F) : List F × List F := (cH2 σ₀ A₀ B₀ C₀ Ua Ub Uc, pC 0)

theorem cmi_H2 {K : Key p} (hX : Slices K) (a b c : F) :
    crossMixInv K ⟨a, b, c, b * 168⟩ =
      ⟨a - (c - a * 143 - (bsFold b 0).2) * 196883 - (bsFold b 0).1, b,
        c - a * 143 - (bsFold b 0).2, 0⟩ := by
  simp only [crossMixInv, hX.xd_self, hX.xb_zero_mask]

theorem eval_H2 {K : Key p} (hX : Slices K) (A₀ B₀ C₀ Ua Ub Uc τ : F) :
    crossMixInv K ⟨A₀ + τ * Ua, B₀ + τ * Ub, C₀ + τ * Uc, (B₀ + τ * Ub) * 168⟩ =
      ⟨peval (LH2 (sig (B₀ + τ * Ub, 0)) A₀ B₀ C₀ Ua Ub Uc).1 τ,
        peval (LH2 (sig (B₀ + τ * Ub, 0)) A₀ B₀ C₀ Ua Ub Uc).2 τ,
        peval (RH2 (sig (B₀ + τ * Ub, 0)) A₀ B₀ C₀ Ua Ub Uc).1 τ,
        peval (RH2 (sig (B₀ + τ * Ub, 0)) A₀ B₀ C₀ Ua Ub Uc).2 τ⟩ := by
  rw [cmi_H2 hX]
  simp only [LH2, RH2, cH2, f1H2, peval_psub, peval_padd, peval_pmul, peval_pscale, peval_cs,
    peval_pC, peval_lin, bsFold_fst, bsFold_snd, sig, St.mk.injEq]
  refine ⟨?_, trivial, ?_, trivial⟩ <;> grind

theorem pattern_H2 {σ₀ σ₄ σ₃ σ₂ σ₁ : F} (h₄ : σ₄ = 1 ∨ σ₄ = -1) (h₃ : σ₃ = 1 ∨ σ₃ = -1)
    (h₂ : σ₂ = 1 ∨ σ₂ = -1) (h₁ : σ₁ = 1 ∨ σ₁ = -1) {A₀ B₀ C₀ Ua Ub Uc : F} (hUb : Ub ≠ 0) :
    PatternN 32 (out4 σ₄ σ₃ σ₂ σ₁ (LH2 σ₀ A₀ B₀ C₀ Ua Ub Uc) (RH2 σ₀ A₀ B₀ C₀ Ua Ub Uc)) := by
  have eb : Exact (cs [B₀, Ub]) 1 := Exact.sub_const _ (Nat.le_refl 1) (exact_lin B₀ hUb)
  have ef1 : Exact (f1H2 B₀ Ub) 2 :=
    Exact.add_low (Exact.sub_low (Exact.mul eb eb) (degLe_pC _) (by omega)) (degLe_lin _ _)
      (by omega)
  have dc : DegLe (cH2 σ₀ A₀ B₀ C₀ Ua Ub Uc) 1 :=
    ((degLe_lin _ _).sub ((degLe_lin _ _).scale _)).sub
      ((DegLe.sub_const _ (degLe_lin _ _)).scale _)
  have ea : Exact (LH2 σ₀ A₀ B₀ C₀ Ua Ub Uc).1 2 :=
    Exact.low_sub ((degLe_lin _ _).sub (dc.scale _)) ef1 (by omega)
  exact pattern_lifted h₄ h₃ h₂ h₁ (Exact.sub_const _ (by omega) ea) eb (dc.mono (by omega))
    ((degLe_pC 0).mono (Nat.zero_le 1))

/-! ### H₁: d′ moves -/

def bH1 (D₀ Ud : F) : List F := pscale 744 [D₀, Ud]
def f1H1 (D₀ Ud : F) : List F :=
  padd (psub (pmul (cs (bH1 D₀ Ud)) (cs (bH1 D₀ Ud))) (pmul (cs [D₀, Ud]) (cs [D₀, Ud])))
    (bH1 D₀ Ud)
def f2H1 (σ₀ D₀ Ud : F) : List F :=
  padd (pmul (pscale (2 * σ₀) (cs (bH1 D₀ Ud))) (cs [D₀, Ud])) [D₀, Ud]
def cH1 (σ₀ A₀ C₀ D₀ Ua Uc Ud : F) : List F :=
  psub (psub [C₀, Uc] (pscale 143 [A₀, Ua])) (f2H1 σ₀ D₀ Ud)
def LH1 (σ₀ A₀ C₀ D₀ Ua Uc Ud : F) : List F × List F :=
  (psub (psub [A₀, Ua] (pscale 196883 (cH1 σ₀ A₀ C₀ D₀ Ua Uc Ud))) (f1H1 D₀ Ud), bH1 D₀ Ud)
def RH1 (σ₀ A₀ C₀ D₀ Ua Uc Ud : F) : List F × List F := (cH1 σ₀ A₀ C₀ D₀ Ua Uc Ud, [D₀, Ud])

theorem cmi_H1 {K : Key p} (hX : Slices K) (a c d : F) :
    crossMixInv K ⟨a, 0, c, d⟩ =
      ⟨a - (c - a * 143 - (bsFold (d * 744) d).2) * 196883 - (bsFold (d * 744) d).1, d * 744,
        c - a * 143 - (bsFold (d * 744) d).2, d⟩ := by
  simp only [crossMixInv, hX.xd_zero_mask, hX.xb_zero]

theorem eval_H1 {K : Key p} (hX : Slices K) (A₀ C₀ D₀ Ua Uc Ud τ : F) :
    crossMixInv K ⟨A₀ + τ * Ua, 0, C₀ + τ * Uc, D₀ + τ * Ud⟩ =
      ⟨peval (LH1 (sig ((D₀ + τ * Ud) * 744, D₀ + τ * Ud)) A₀ C₀ D₀ Ua Uc Ud).1 τ,
        peval (LH1 (sig ((D₀ + τ * Ud) * 744, D₀ + τ * Ud)) A₀ C₀ D₀ Ua Uc Ud).2 τ,
        peval (RH1 (sig ((D₀ + τ * Ud) * 744, D₀ + τ * Ud)) A₀ C₀ D₀ Ua Uc Ud).1 τ,
        peval (RH1 (sig ((D₀ + τ * Ud) * 744, D₀ + τ * Ud)) A₀ C₀ D₀ Ua Uc Ud).2 τ⟩ := by
  rw [cmi_H1 hX]
  simp only [LH1, RH1, cH1, f1H1, f2H1, bH1, peval_psub, peval_padd, peval_pmul, peval_pscale,
    peval_cs, peval_lin, bsFold_fst, bsFold_snd, sig, St.mk.injEq]
  refine ⟨?_, ?_, ?_, trivial⟩ <;> grind

/-- The top coefficient of the left half's first coordinate along a line of H₁. -/
theorem top_H1 (σ₀ A₀ C₀ D₀ Ua Uc Ud : F) :
    DegLe (LH1 σ₀ A₀ C₀ D₀ Ua Uc Ud).1 2 ∧ coeff (LH1 σ₀ A₀ C₀ D₀ Ua Uc Ud).1 2 =
      (2 * 196883 * 744 * σ₀ - 744 * 744 + 1) * (Ud * Ud) := by
  have hd : DegLe (cs [D₀, Ud]) 1 := DegLe.sub_const _ (degLe_lin _ _)
  have hb : DegLe (cs (bH1 D₀ Ud)) 1 := DegLe.sub_const _ ((degLe_lin _ _).scale _)
  have cd : coeff (cs [D₀, Ud]) 1 = Ud := by
    simp only [cs]; rw [coeff_sub_const_succ, coeff_lin_one]
  have cb : coeff (cs (bH1 D₀ Ud)) 1 = 744 * Ud := by
    simp only [cs, bH1]; rw [coeff_sub_const_succ, coeff_pscale, coeff_lin_one]
  obtain ⟨tb1, tb2⟩ := pmul_top _ _ 1 1 hb hb
  obtain ⟨td1, td2⟩ := pmul_top _ _ 1 1 hd hd
  obtain ⟨tf1, tf2⟩ := pmul_top _ _ 1 1 (hb.scale (2 * σ₀)) hd
  have hl1 : DegLe [A₀, Ua] 2 := (degLe_lin _ _).mono (by omega)
  have hl2 : DegLe [C₀, Uc] 2 := (degLe_lin _ _).mono (by omega)
  have hl3 : DegLe [D₀, Ud] 2 := (degLe_lin _ _).mono (by omega)
  have hb2 : DegLe (bH1 D₀ Ud) 2 := ((degLe_lin _ _).scale _).mono (by omega)
  have dF2 : DegLe (f2H1 σ₀ D₀ Ud) 2 := tf1.add hl3
  have dC : DegLe (cH1 σ₀ A₀ C₀ D₀ Ua Uc Ud) 2 := (hl2.sub (hl1.scale _)).sub dF2
  have dF1 : DegLe (f1H1 D₀ Ud) 2 := (tb1.sub td1).add hb2
  refine ⟨(hl1.sub (dC.scale _)).sub dF1, ?_⟩
  simp only [LH1, cH1, f1H1, f2H1, coeff_psub, coeff_padd, coeff_pscale]
  rw [tb2, td2, coeff_pscale, cb, cd] at *
  simp only [coeff_lin_two, bH1, coeff_pscale] at *
  grind

theorem kappa_one : (2 * 196883 * 744 * 1 - 744 * 744 + 1 : F) = 292408369 := by grind

theorem kappa_neg : (2 * 196883 * 744 * (-1) - 744 * 744 + 1 : F) = -293515439 := by grind

theorem pattern_H1 (hp : 2 ^ 30 < p) {σ₀ σ₄ σ₃ σ₂ σ₁ : F} (h₀ : σ₀ = 1 ∨ σ₀ = -1)
    (h₄ : σ₄ = 1 ∨ σ₄ = -1) (h₃ : σ₃ = 1 ∨ σ₃ = -1) (h₂ : σ₂ = 1 ∨ σ₂ = -1)
    (h₁ : σ₁ = 1 ∨ σ₁ = -1) {A₀ C₀ D₀ Ua Uc Ud : F} (hUd : Ud ≠ 0) :
    PatternN 32 (out4 σ₄ σ₃ σ₂ σ₁ (LH1 σ₀ A₀ C₀ D₀ Ua Uc Ud) (RH1 σ₀ A₀ C₀ D₀ Ua Uc Ud)) := by
  have h744 : (744 : F) ≠ 0 := fun h => by
    have h1 := congrArg Fin.val h
    have h2 : (744 : F).val = 744 := by show 744 % p = 744; exact Nat.mod_eq_of_lt (by omega)
    have h3 : (0 : F).val = 0 := by show 0 % p = 0; exact Nat.zero_mod p
    omega
  have eb : Exact (cs (bH1 D₀ Ud)) 1 :=
    Exact.sub_const _ (Nat.le_refl 1) ((exact_lin D₀ hUd).scale h744)
  obtain ⟨dA, cA⟩ := top_H1 σ₀ A₀ C₀ D₀ Ua Uc Ud
  have hk : 2 * 196883 * 744 * σ₀ - 744 * 744 + 1 ≠ (0 : F) := by
    have h3 : (0 : F).val = 0 := by show 0 % p = 0; exact Nat.zero_mod p
    have n1 : (292408369 : F) ≠ 0 := fun h => by
      have h1 := congrArg Fin.val h
      have h2 : (292408369 : F).val = 292408369 := by
        show 292408369 % p = 292408369; exact Nat.mod_eq_of_lt (by omega)
      omega
    have n2 : (293515439 : F) ≠ 0 := fun h => by
      have h1 := congrArg Fin.val h
      have h2 : (293515439 : F).val = 293515439 := by
        show 293515439 % p = 293515439; exact Nat.mod_eq_of_lt (by omega)
      omega
    rcases h₀ with rfl | rfl
    · rw [kappa_one]; exact n1
    · rw [kappa_neg]; intro h; apply n2; rw [show (293515439 : F) = -(-293515439) by grind, h]
      grind
  have ea : Exact (LH1 σ₀ A₀ C₀ D₀ Ua Uc Ud).1 2 :=
    ⟨dA, by rw [cA]; exact Modulus.mul_ne hk (Modulus.mul_ne hUd hUd)⟩
  have hd : DegLe (cs [D₀, Ud]) 1 := DegLe.sub_const _ (degLe_lin _ _)
  have dC : DegLe (cH1 σ₀ A₀ C₀ D₀ Ua Uc Ud) 2 :=
    (((degLe_lin _ _).mono (by omega)).sub (((degLe_lin _ _).mono (by omega)).scale _)).sub
      ((DegLe.mul (eb.deg.scale _) hd).add ((degLe_lin _ _).mono (by omega)))
  exact pattern_lifted h₄ h₃ h₂ h₁ (Exact.sub_const _ (by omega) ea) eb dC (degLe_lin _ _)


/-! ### No such line maps into a hyperplane -/

/-- Along a line of H₂ on which b′ moves, the inverse cross-mix and four inverse Feistel steps
map into no hyperplane, once p > 1024: 32 sign patterns, each a nonzero polynomial of degree
at most 32. -/
theorem lifted2 (hp : 1024 < p) {K : Key p} (hX : Slices K) {η : St p} (hη : NZ η)
    {e A₀ B₀ C₀ Ua Ub Uc : F} (hUb : Ub ≠ 0)
    (h : ∀ τ, dot η (feistel4Inv (crossMixInv K
      ⟨A₀ + τ * Ua, B₀ + τ * Ub, C₀ + τ * Uc, (B₀ + τ * Ub) * 168⟩)) = e) : False := by
  let Q : F → F → F → F → F → List F := fun σ₀ σ₄ σ₃ σ₂ σ₁ =>
    lin4 η.a η.b η.c η.d e
      (out4 σ₄ σ₃ σ₂ σ₁ (LH2 σ₀ A₀ B₀ C₀ Ua Ub Uc) (RH2 σ₀ A₀ B₀ C₀ Ua Ub Uc)).1.1
      (out4 σ₄ σ₃ σ₂ σ₁ (LH2 σ₀ A₀ B₀ C₀ Ua Ub Uc) (RH2 σ₀ A₀ B₀ C₀ Ua Ub Uc)).1.2
      (out4 σ₄ σ₃ σ₂ σ₁ (LH2 σ₀ A₀ B₀ C₀ Ua Ub Uc) (RH2 σ₀ A₀ B₀ C₀ Ua Ub Uc)).2.1
      (out4 σ₄ σ₃ σ₂ σ₁ (LH2 σ₀ A₀ B₀ C₀ Ua Ub Uc) (RH2 σ₀ A₀ B₀ C₀ Ua Ub Uc)).2.2
  have hQ : ∀ σ₀ σ₄ σ₃ σ₂ σ₁ : F, (σ₀ = 1 ∨ σ₀ = -1) → (σ₄ = 1 ∨ σ₄ = -1) →
      (σ₃ = 1 ∨ σ₃ = -1) → (σ₂ = 1 ∨ σ₂ = -1) → (σ₁ = 1 ∨ σ₁ = -1) →
      ∃ d, d ≤ 32 ∧ Exact (Q σ₀ σ₄ σ₃ σ₂ σ₁) d := by
    intro σ₀ σ₄ σ₃ σ₂ σ₁ _ h₄ h₃ h₂ h₁
    obtain ⟨d₁, d₂, d₃, d₄, h12, h23, h34, h4, h32, e1, e2, e3, e4⟩ :=
      pattern_H2 (σ₀ := σ₀) h₄ h₃ h₂ h₁ (A₀ := A₀) (B₀ := B₀) (C₀ := C₀) (Ua := Ua) (Uc := Uc) hUb
    obtain ⟨d, _, hd, hq⟩ := lin4_exact e1 e2 e3 e4 h12 h23 h34 h4 hη
    exact ⟨d, by omega, hq⟩
  let T := both (fun σ₀ => both (fun σ₄ => both (fun σ₃ => both (fun σ₂ =>
    both (fun σ₁ => Q σ₀ σ₄ σ₃ σ₂ σ₁)))))
  obtain ⟨D, hD, hT⟩ : ∃ D, D ≤ 2 * (2 * (2 * (2 * (2 * 32)))) ∧ Exact T D :=
    Exact.both (fun σ₀ h₀ => Exact.both (fun σ₄ h₄ => Exact.both (fun σ₃ h₃ =>
      Exact.both (fun σ₂ h₂ => Exact.both (fun σ₁ h₁ => hQ σ₀ σ₄ σ₃ σ₂ σ₁ h₀ h₄ h₃ h₂ h₁)))))
  have hz : ∀ τ, peval T τ = 0 := by
    intro τ
    let σ₀ := sig (B₀ + τ * Ub, 0)
    obtain ⟨σ₄, σ₃, σ₂, σ₁, h₄, h₃, h₂, h₁, hev⟩ :=
      out4_eval (LH2 σ₀ A₀ B₀ C₀ Ua Ub Uc) (RH2 σ₀ A₀ B₀ C₀ Ua Ub Uc) τ
    have hq : peval (Q σ₀ σ₄ σ₃ σ₂ σ₁) τ = 0 := by
      have ht := h τ
      rw [eval_H2 hX, hev] at ht
      simp only [Q, peval_lin4]
      simp only [dot] at ht
      grind
    exact peval_both_zero (sig_cases _) (peval_both_zero h₄ (peval_both_zero h₃
      (peval_both_zero h₂ (peval_both_zero h₁ hq))))
  have := hT.p_le hz
  omega

/-- The same along a line of H₁ on which d′ moves, once p > 2³⁰. -/
theorem lifted1 (hp : 2 ^ 30 < p) {K : Key p} (hX : Slices K) {η : St p} (hη : NZ η)
    {e A₀ C₀ D₀ Ua Uc Ud : F} (hUd : Ud ≠ 0)
    (h : ∀ τ, dot η (feistel4Inv (crossMixInv K
      ⟨A₀ + τ * Ua, 0, C₀ + τ * Uc, D₀ + τ * Ud⟩)) = e) : False := by
  let Q : F → F → F → F → F → List F := fun σ₀ σ₄ σ₃ σ₂ σ₁ =>
    lin4 η.a η.b η.c η.d e
      (out4 σ₄ σ₃ σ₂ σ₁ (LH1 σ₀ A₀ C₀ D₀ Ua Uc Ud) (RH1 σ₀ A₀ C₀ D₀ Ua Uc Ud)).1.1
      (out4 σ₄ σ₃ σ₂ σ₁ (LH1 σ₀ A₀ C₀ D₀ Ua Uc Ud) (RH1 σ₀ A₀ C₀ D₀ Ua Uc Ud)).1.2
      (out4 σ₄ σ₃ σ₂ σ₁ (LH1 σ₀ A₀ C₀ D₀ Ua Uc Ud) (RH1 σ₀ A₀ C₀ D₀ Ua Uc Ud)).2.1
      (out4 σ₄ σ₃ σ₂ σ₁ (LH1 σ₀ A₀ C₀ D₀ Ua Uc Ud) (RH1 σ₀ A₀ C₀ D₀ Ua Uc Ud)).2.2
  have hQ : ∀ σ₀ σ₄ σ₃ σ₂ σ₁ : F, (σ₀ = 1 ∨ σ₀ = -1) → (σ₄ = 1 ∨ σ₄ = -1) →
      (σ₃ = 1 ∨ σ₃ = -1) → (σ₂ = 1 ∨ σ₂ = -1) → (σ₁ = 1 ∨ σ₁ = -1) →
      ∃ d, d ≤ 32 ∧ Exact (Q σ₀ σ₄ σ₃ σ₂ σ₁) d := by
    intro σ₀ σ₄ σ₃ σ₂ σ₁ h₀ h₄ h₃ h₂ h₁
    obtain ⟨d₁, d₂, d₃, d₄, h12, h23, h34, h4, h32, e1, e2, e3, e4⟩ :=
      pattern_H1 hp h₀ h₄ h₃ h₂ h₁ (A₀ := A₀) (C₀ := C₀) (D₀ := D₀) (Ua := Ua) (Uc := Uc) hUd
    obtain ⟨d, _, hd, hq⟩ := lin4_exact e1 e2 e3 e4 h12 h23 h34 h4 hη
    exact ⟨d, by omega, hq⟩
  let T := both (fun σ₀ => both (fun σ₄ => both (fun σ₃ => both (fun σ₂ =>
    both (fun σ₁ => Q σ₀ σ₄ σ₃ σ₂ σ₁)))))
  obtain ⟨D, hD, hT⟩ : ∃ D, D ≤ 2 * (2 * (2 * (2 * (2 * 32)))) ∧ Exact T D :=
    Exact.both (fun σ₀ h₀ => Exact.both (fun σ₄ h₄ => Exact.both (fun σ₃ h₃ =>
      Exact.both (fun σ₂ h₂ => Exact.both (fun σ₁ h₁ => hQ σ₀ σ₄ σ₃ σ₂ σ₁ h₀ h₄ h₃ h₂ h₁)))))
  have hz : ∀ τ, peval T τ = 0 := by
    intro τ
    let σ₀ := sig ((D₀ + τ * Ud) * 744, D₀ + τ * Ud)
    obtain ⟨σ₄, σ₃, σ₂, σ₁, h₄, h₃, h₂, h₁, hev⟩ :=
      out4_eval (LH1 σ₀ A₀ C₀ D₀ Ua Uc Ud) (RH1 σ₀ A₀ C₀ D₀ Ua Uc Ud) τ
    have hq : peval (Q σ₀ σ₄ σ₃ σ₂ σ₁) τ = 0 := by
      have ht := h τ
      rw [eval_H1 hX, hev] at ht
      simp only [Q, peval_lin4]
      simp only [dot] at ht
      grind
    exact peval_both_zero (sig_cases _) (peval_both_zero h₄ (peval_both_zero h₃
      (peval_both_zero h₂ (peval_both_zero h₁ hq))))
  have := hT.p_le hz
  have : (1024 : Nat) < 2 ^ 30 := by decide
  omega


/-! ## Exceptional lines and planes -/

/-- A 3 × 3 homogeneous system with nonzero determinant has only the zero solution. -/
theorem sol3 {x y z m11 m12 m13 m21 m22 m23 m31 m32 m33 : F}
    (h1 : x * m11 + y * m12 + z * m13 = 0) (h2 : x * m21 + y * m22 + z * m23 = 0)
    (h3 : x * m31 + y * m32 + z * m33 = 0)
    (hdet : m11 * (m22 * m33 - m23 * m32) - m12 * (m21 * m33 - m23 * m31) +
      m13 * (m21 * m32 - m22 * m31) ≠ 0) : x = 0 ∧ y = 0 ∧ z = 0 := by
  have ex : (m11 * (m22 * m33 - m23 * m32) - m12 * (m21 * m33 - m23 * m31) +
      m13 * (m21 * m32 - m22 * m31)) * x =
      (m22 * m33 - m23 * m32) * (x * m11 + y * m12 + z * m13) -
      (m12 * m33 - m13 * m32) * (x * m21 + y * m22 + z * m23) +
      (m12 * m23 - m13 * m22) * (x * m31 + y * m32 + z * m33) := by grind
  have ey : (m11 * (m22 * m33 - m23 * m32) - m12 * (m21 * m33 - m23 * m31) +
      m13 * (m21 * m32 - m22 * m31)) * y =
      -(m21 * m33 - m23 * m31) * (x * m11 + y * m12 + z * m13) +
      (m11 * m33 - m13 * m31) * (x * m21 + y * m22 + z * m23) -
      (m11 * m23 - m13 * m21) * (x * m31 + y * m32 + z * m33) := by grind
  have ez : (m11 * (m22 * m33 - m23 * m32) - m12 * (m21 * m33 - m23 * m31) +
      m13 * (m21 * m32 - m22 * m31)) * z =
      (m21 * m32 - m22 * m31) * (x * m11 + y * m12 + z * m13) -
      (m11 * m32 - m12 * m31) * (x * m21 + y * m22 + z * m23) +
      (m11 * m22 - m12 * m21) * (x * m31 + y * m32 + z * m33) := by grind
  rw [h1, h2, h3] at ex ey ez
  refine ⟨cancelL hdet (by rw [ex]; grind), cancelL hdet (by rw [ey]; grind),
    cancelL hdet (by rw [ez]; grind)⟩

/-- `det [u; v; w]` on the first three coordinates. -/
def det3 (u v w : St p) : F :=
  u.a * (v.b * w.c - v.c * w.b) - u.b * (v.a * w.c - v.c * w.a) + u.c * (v.a * w.b - v.b * w.a)

/-- `x − y`. -/
def sdiff (x y : St p) : St p := ⟨x.a - y.a, x.b - y.b, x.c - y.c, x.d - y.d⟩

/-- Four points with last coordinate 0 whose differences have nonzero determinant lie in no
plane given by two independent functionals. -/
theorem plane_kill {η₁ η₂ : St p} (hη : Indep η₁ η₂) {e₁ e₂ : F} {P₀ P₁ P₂ P₃ : St p}
    (hd : P₀.d = 0 ∧ P₁.d = 0 ∧ P₂.d = 0 ∧ P₃.d = 0)
    (hdet : det3 (sdiff P₁ P₀) (sdiff P₂ P₀) (sdiff P₃ P₀) ≠ 0)
    (g0 : dot η₁ P₀ = e₁ ∧ dot η₂ P₀ = e₂) (g1 : dot η₁ P₁ = e₁ ∧ dot η₂ P₁ = e₂)
    (g2 : dot η₁ P₂ = e₁ ∧ dot η₂ P₂ = e₂) (g3 : dot η₁ P₃ = e₁ ∧ dot η₂ P₃ = e₂) : False := by
  have key : ∀ η : St p, dot η P₀ = dot η P₁ → dot η P₀ = dot η P₂ → dot η P₀ = dot η P₃ →
      η.a = 0 ∧ η.b = 0 ∧ η.c = 0 := by
    intro η h1 h2 h3
    obtain ⟨d0, d1, d2, d3⟩ := hd
    simp only [dot, d0, d1, d2, d3] at h1 h2 h3
    have k1 : η.a * (P₁.a - P₀.a) + η.b * (P₁.b - P₀.b) + η.c * (P₁.c - P₀.c) = 0 := by grind
    have k2 : η.a * (P₂.a - P₀.a) + η.b * (P₂.b - P₀.b) + η.c * (P₂.c - P₀.c) = 0 := by grind
    have k3 : η.a * (P₃.a - P₀.a) + η.b * (P₃.b - P₀.b) + η.c * (P₃.c - P₀.c) = 0 := by grind
    exact sol3 k1 k2 k3 hdet
  obtain ⟨a1, b1, c1⟩ := key η₁ (by rw [g0.1, g1.1]) (by rw [g0.1, g2.1]) (by rw [g0.1, g3.1])
  obtain ⟨a2, b2, c2⟩ := key η₂ (by rw [g0.2, g1.2]) (by rw [g0.2, g2.2]) (by rw [g0.2, g3.2])
  have := hη η₂.d (-η₁.d) (by rw [a1, a2]; grind) (by rw [b1, b2]; grind) (by rw [c1, c2]; grind)
    (by grind)
  have hd1 : η₁.d = 0 := by have := this.2; grind
  exact Modulus.one_ne_zero (p := p) (hη 1 0 (by rw [a1]; grind) (by rw [b1]; grind)
    (by rw [c1]; grind) (by rw [hd1]; grind)).1

/-- The exceptional lines lie in no plane: the hypothesis on p behind Theorem K for planes.
`excOK_127` proves it for 2¹²⁷ − 1. -/
def ExcOK (p : Nat) [NeZero p] : Prop :=
  ∀ a₀ d₀ : Fin p, (d₀ = 0 ∨ d₀ * 744 = -1) → Exceptional a₀ (-1) d₀ →
    ∀ (η₁ η₂ : St p) (e₁ e₂ : Fin p), Indep η₁ η₂ →
      ¬∀ c, dot η₁ (feistel4Inv ⟨a₀, -1, c, d₀⟩) = e₁ ∧ dot η₂ (feistel4Inv ⟨a₀, -1, c, d₀⟩) = e₂

theorem Indep.nz₁ {u v : St p} (h : Indep u v) : NZ u := fun ⟨ha, hb, hc, hd⟩ =>
  Modulus.one_ne_zero (p := p) (h 1 0 (by rw [ha]; grind) (by rw [hb]; grind) (by rw [hc]; grind)
    (by rw [hd]; grind)).1

/-! ## Lines of the slices -/

theorem dir_zero {Ua Uc : F} (ha : Ua - (Uc - Ua * 143) * 196883 = 0) (hc : Uc - Ua * 143 = 0) :
    Ua = 0 ∧ Uc = 0 := by
  have h1 : Ua = 0 := by rw [hc] at ha; grind
  exact ⟨h1, by rw [h1] at hc; grind⟩

/-- **Lines of H₂.**  Four inverse Feistel steps, after the inverse cross-mix, map no line of
H₂ into a plane. -/
theorem lineH2 (hp : 1024 < p) {K : Key p} (hX : Slices K) (hexc : ExcOK p) {η₁ η₂ : St p}
    (hη : Indep η₁ η₂) {e₁ e₂ A₀ B₀ C₀ Ua Ub Uc : F} (hU : ¬(Ua = 0 ∧ Ub = 0 ∧ Uc = 0))
    (h : ∀ τ, dot η₁ (feistel4Inv (crossMixInv K
        ⟨A₀ + τ * Ua, B₀ + τ * Ub, C₀ + τ * Uc, (B₀ + τ * Ub) * 168⟩)) = e₁ ∧
      dot η₂ (feistel4Inv (crossMixInv K
        ⟨A₀ + τ * Ua, B₀ + τ * Ub, C₀ + τ * Uc, (B₀ + τ * Ub) * 168⟩)) = e₂) : False := by
  by_cases hUb : Ub = 0
  · subst hUb
    let δc := Uc - Ua * 143
    let δa := Ua - δc * 196883
    let c₀ := C₀ - A₀ * 143 - (bsFold B₀ 0).2
    let a₀ := A₀ - c₀ * 196883 - (bsFold B₀ 0).1
    have hy : ∀ τ : F, crossMixInv K ⟨A₀ + τ * Ua, B₀ + τ * 0, C₀ + τ * Uc, (B₀ + τ * 0) * 168⟩ =
        ⟨a₀ + τ * δa, B₀, c₀ + τ * δc, 0⟩ := by
      intro τ
      rw [show B₀ + τ * 0 = B₀ by grind, cmi_H2 hX]
      simp only [St.mk.injEq, a₀, c₀, δa, δc]
      refine ⟨?_, trivial, ?_, trivial⟩ <;> grind
    have hδ : δa = 0 → δc ≠ 0 := fun ha hc => by
      have := dir_zero ha hc
      exact hU ⟨this.1, rfl, this.2⟩
    by_cases hx : δa = 0 ∧ Exceptional a₀ B₀ 0
    · obtain ⟨ha, hB, hv⟩ := hx
      apply hexc a₀ 0 (Or.inl rfl) ⟨rfl, by rw [← hB]; exact hv⟩ η₁ η₂ e₁ e₂ hη
      intro c
      obtain ⟨τ, hτ⟩ := solve (hδ ha) (c - c₀)
      have ht := h τ
      rw [hy τ, ha, show c₀ + τ * δc = c by grind, show a₀ + τ * 0 = a₀ by grind, hB] at ht
      exact ht
    · apply hline (by omega) hη.nz₁ (e := e₁) (a₀ := a₀) (δa := δa) (b₀ := B₀) (c₀ := c₀)
        (δc := δc) (d₀ := 0)
      · by_cases ha : δa = 0
        · exact Or.inr ⟨ha, hδ ha, fun hE => hx ⟨ha, hE⟩⟩
        · exact Or.inl ha
      · intro τ; rw [← hy τ]; exact (h τ).1
  · exact lifted2 hp hX hη.nz₁ hUb (fun τ => (h τ).1)

/-- **Lines of H₁**, the same, once p > 2³⁰. -/
theorem lineH1 (hp : 2 ^ 30 < p) {K : Key p} (hX : Slices K) (hexc : ExcOK p) {η₁ η₂ : St p}
    (hη : Indep η₁ η₂) {e₁ e₂ A₀ C₀ D₀ Ua Uc Ud : F} (hU : ¬(Ua = 0 ∧ Uc = 0 ∧ Ud = 0))
    (h : ∀ τ, dot η₁ (feistel4Inv (crossMixInv K
        ⟨A₀ + τ * Ua, 0, C₀ + τ * Uc, D₀ + τ * Ud⟩)) = e₁ ∧
      dot η₂ (feistel4Inv (crossMixInv K ⟨A₀ + τ * Ua, 0, C₀ + τ * Uc, D₀ + τ * Ud⟩)) = e₂) :
    False := by
  by_cases hUd : Ud = 0
  · subst hUd
    let δc := Uc - Ua * 143
    let δa := Ua - δc * 196883
    let c₀ := C₀ - A₀ * 143 - (bsFold (D₀ * 744) D₀).2
    let a₀ := A₀ - c₀ * 196883 - (bsFold (D₀ * 744) D₀).1
    have hy : ∀ τ : F, crossMixInv K ⟨A₀ + τ * Ua, 0, C₀ + τ * Uc, D₀ + τ * 0⟩ =
        ⟨a₀ + τ * δa, D₀ * 744, c₀ + τ * δc, D₀⟩ := by
      intro τ
      rw [show D₀ + τ * 0 = D₀ by grind, cmi_H1 hX]
      simp only [St.mk.injEq, a₀, c₀, δa, δc]
      refine ⟨?_, trivial, ?_, trivial⟩ <;> grind
    have hδ : δa = 0 → δc ≠ 0 := fun ha hc => by
      have := dir_zero ha hc
      exact hU ⟨this.1, this.2, rfl⟩
    by_cases hx : δa = 0 ∧ Exceptional a₀ (D₀ * 744) D₀
    · obtain ⟨ha, hB, hv⟩ := hx
      apply hexc a₀ D₀ (Or.inr hB) ⟨rfl, by rw [← hB]; exact hv⟩ η₁ η₂ e₁ e₂ hη
      intro c
      obtain ⟨τ, hτ⟩ := solve (hδ ha) (c - c₀)
      have ht := h τ
      rw [hy τ, ha, show c₀ + τ * δc = c by grind, show a₀ + τ * 0 = a₀ by grind, hB] at ht
      exact ht
    · apply hline (by omega) hη.nz₁ (e := e₁) (a₀ := a₀) (δa := δa) (b₀ := D₀ * 744) (c₀ := c₀)
        (δc := δc) (d₀ := D₀)
      · by_cases ha : δa = 0
        · exact Or.inr ⟨ha, hδ ha, fun hE => hx ⟨ha, hE⟩⟩
        · exact Or.inl ha
      · intro τ; rw [← hy τ]; exact (h τ).1
  · exact lifted1 hp hX hη.nz₁ hUd (fun τ => (h τ).1)


/-! ## The reduction and the round -/

/-- **The XOR-free core for planes.**  For any key with the slice facts, once p > 2³⁰ and the
exceptional lines lie in no plane: no plane W has its whole preimage under the cross-mix and
four Feistel steps inside a plane. -/
theorem core_no_plane (hp : 2 ^ 30 < p) {K : Key p} (hX : Slices K) (hexc : ExcOK p)
    {w₀ w₁ w₂ : St p} (hw : Indep w₁ w₂) {η₁ η₂ : St p} (hη : Indep η₁ η₂) {e₁ e₂ : F}
    (h : ∀ s t, dot η₁ (feistel4Inv (crossMixInv K (pl w₀ w₁ w₂ s t))) = e₁ ∧
      dot η₂ (feistel4Inv (crossMixInv K (pl w₀ w₁ w₂ s t))) = e₂) : False := by
  have h1024 : 1024 < p := by have : (1024 : Nat) < 2 ^ 30 := by decide
                              omega
  have hw0 : ∀ s t : F, s * w₁.a + t * w₂.a = 0 → s * w₁.b + t * w₂.b = 0 →
      s * w₁.c + t * w₂.c = 0 → s * w₁.d + t * w₂.d = 0 → s = 0 ∧ t = 0 := hw
  let φ₀ := w₀.d - w₀.b * 168
  let φ₁ := w₁.d - w₁.b * 168
  let φ₂ := w₂.d - w₂.b * 168
  by_cases hφ : φ₁ = 0 ∧ φ₂ = 0
  · by_cases hφ0 : φ₀ = 0
    · -- W lies in H₂
      apply lineH2 h1024 hX hexc hη (A₀ := w₀.a) (B₀ := w₀.b) (C₀ := w₀.c) (Ua := w₁.a)
        (Ub := w₁.b) (Uc := w₁.c)
      · intro ⟨ha, hb, hc⟩
        have hd : w₁.d = 0 := by have := hφ.1; simp only [φ₁, hb] at this; grind
        have := hw0 1 0 (by rw [ha]; grind) (by rw [hb]; grind) (by rw [hc]; grind)
          (by rw [hd]; grind)
        exact Modulus.one_ne_zero (p := p) this.1
      · intro τ
        have e : (⟨w₀.a + τ * w₁.a, w₀.b + τ * w₁.b, w₀.c + τ * w₁.c, (w₀.b + τ * w₁.b) * 168⟩ :
            St p) = pl w₀ w₁ w₂ τ 0 := by
          simp only [pl, St.mk.injEq]
          have h0 := hφ0; have h1 := hφ.1
          simp only [φ₀, φ₁] at h0 h1
          refine ⟨by grind, by grind, by grind, by grind⟩
        rw [e]; exact h τ 0
    · by_cases hψ : w₁.b = 0 ∧ w₂.b = 0
      · -- W fixes b′ and d′
        have hd1 : w₁.d = 0 := by have := hφ.1; simp only [φ₁, hψ.1] at this; grind
        have hd2 : w₂.d = 0 := by have := hφ.2; simp only [φ₂, hψ.2] at this; grind
        let d₀ := K.xd w₀.b w₀.d
        let b₀ := K.xb d₀ w₀.b
        let det := w₁.a * w₂.c - w₂.a * w₁.c
        have hdet : det ≠ 0 := by
          intro h0
          have e1 := hw0 w₂.c (-w₁.c) (by simp only [det] at h0; grind) (by rw [hψ.1, hψ.2]; grind)
            (by grind) (by rw [hd1, hd2]; grind)
          have e2 := hw0 w₂.a (-w₁.a) (by grind) (by rw [hψ.1, hψ.2]; grind)
            (by simp only [det] at h0; grind) (by rw [hd1, hd2]; grind)
          have := hw0 1 0 (by grind) (by rw [hψ.1]; grind) (by grind) (by rw [hd1]; grind)
          exact Modulus.one_ne_zero (p := p) this.1
        apply hstar (by omega) hη.nz₁ (e := e₁) (a₀ := 0) (δa := 1) (b₀ := b₀) (c₀ := 0) (δc := 0)
          (d₀ := d₀) (Or.inl (Modulus.one_ne_zero (p := p)))
        intro τ
        let za := 0 + τ * 1 + (0 + τ * 0) * 196883 + (bsFold b₀ d₀).1
        let zc := 0 + τ * 0 + za * 143 + (bsFold b₀ d₀).2
        obtain ⟨s, hs⟩ := solve hdet ((za - w₀.a) * w₂.c - w₂.a * (zc - w₀.c))
        obtain ⟨t, ht⟩ := solve hdet (w₁.a * (zc - w₀.c) - w₁.c * (za - w₀.a))
        have ea : w₀.a + s * w₁.a + t * w₂.a = za := by
          apply eqL hdet; simp only [det] at hs ht ⊢; grind
        have ec : w₀.c + s * w₁.c + t * w₂.c = zc := by
          apply eqL hdet; simp only [det] at hs ht ⊢; grind
        have hz : pl w₀ w₁ w₂ s t = ⟨za, w₀.b, zc, w₀.d⟩ := by
          simp only [pl, St.mk.injEq, hψ.1, hψ.2, hd1, hd2]
          exact ⟨ea, by grind, ec, by grind⟩
        have hc : crossMixInv K (pl w₀ w₁ w₂ s t) = ⟨0 + τ * 1, b₀, 0 + τ * 0, d₀⟩ := by
          rw [hz]
          simp only [crossMixInv, St.mk.injEq]
          refine ⟨?_, rfl, ?_, rfl⟩ <;> simp only [zc, za] <;> grind
        rw [← hc]; exact (h s t).1
      · -- a line of W ∩ H₁
        obtain ⟨s₀, t₀, hst⟩ := solve2 hψ (-w₀.b)
        apply lineH1 hp hX hexc hη (A₀ := w₀.a + s₀ * w₁.a + t₀ * w₂.a)
          (C₀ := w₀.c + s₀ * w₁.c + t₀ * w₂.c) (D₀ := w₀.d + s₀ * w₁.d + t₀ * w₂.d)
          (Ua := w₂.b * w₁.a - w₁.b * w₂.a) (Uc := w₂.b * w₁.c - w₁.b * w₂.c)
          (Ud := w₂.b * w₁.d - w₁.b * w₂.d)
        · intro ⟨ha, hc, hd⟩
          have := hw0 w₂.b (-w₁.b) (by grind) (by grind) (by grind) (by grind)
          exact hψ ⟨by have := this.2; grind, this.1⟩
        · intro τ
          have e : (⟨w₀.a + s₀ * w₁.a + t₀ * w₂.a + τ * (w₂.b * w₁.a - w₁.b * w₂.a), 0,
              w₀.c + s₀ * w₁.c + t₀ * w₂.c + τ * (w₂.b * w₁.c - w₁.b * w₂.c),
              w₀.d + s₀ * w₁.d + t₀ * w₂.d + τ * (w₂.b * w₁.d - w₁.b * w₂.d)⟩ : St p) =
              pl w₀ w₁ w₂ (s₀ + τ * w₂.b) (t₀ + τ * -w₁.b) := by
            simp only [pl, St.mk.injEq]
            refine ⟨by grind, by grind, by grind, by grind⟩
          rw [e]; exact h _ _
  · -- a line of W ∩ H₂
    obtain ⟨s₀, t₀, hst⟩ := solve2 hφ (-φ₀)
    apply lineH2 h1024 hX hexc hη (A₀ := w₀.a + s₀ * w₁.a + t₀ * w₂.a)
      (B₀ := w₀.b + s₀ * w₁.b + t₀ * w₂.b) (C₀ := w₀.c + s₀ * w₁.c + t₀ * w₂.c)
      (Ua := φ₂ * w₁.a - φ₁ * w₂.a) (Ub := φ₂ * w₁.b - φ₁ * w₂.b) (Uc := φ₂ * w₁.c - φ₁ * w₂.c)
    · intro ⟨ha, hb, hc⟩
      have hd : φ₂ * w₁.d - φ₁ * w₂.d = 0 := by simp only [φ₁, φ₂] at hb ⊢; grind
      have := hw0 φ₂ (-φ₁) (by grind) (by grind) (by grind) (by grind)
      exact hφ ⟨by have := this.2; grind, this.1⟩
    · intro τ
      have e : (⟨w₀.a + s₀ * w₁.a + t₀ * w₂.a + τ * (φ₂ * w₁.a - φ₁ * w₂.a),
          w₀.b + s₀ * w₁.b + t₀ * w₂.b + τ * (φ₂ * w₁.b - φ₁ * w₂.b),
          w₀.c + s₀ * w₁.c + t₀ * w₂.c + τ * (φ₂ * w₁.c - φ₁ * w₂.c),
          (w₀.b + s₀ * w₁.b + t₀ * w₂.b + τ * (φ₂ * w₁.b - φ₁ * w₂.b)) * 168⟩ : St p) =
          pl w₀ w₁ w₂ (s₀ + τ * φ₂) (t₀ + τ * -φ₁) := by
        simp only [pl, St.mk.injEq]
        simp only [φ₀, φ₁, φ₂] at hst ⊢
        refine ⟨by grind, by grind, by grind, by grind⟩
      rw [e]; exact h _ _

theorem indep_through {η₁ η₂ : St p} (hη : Indep η₁ η₂) {M : Mat p} (hM : M.det = 1) :
    Indep (ηThrough η₁ M.adj) (ηThrough η₂ M.adj) := by
  intro s t h1 h2 h3 h4
  apply Classical.byContradiction
  intro hne
  have hz : NZ (⟨s * η₁.a + t * η₂.a, s * η₁.b + t * η₂.b, s * η₁.c + t * η₂.c,
      s * η₁.d + t * η₂.d⟩ : St p) := fun ⟨a, b, c, d⟩ => hne (hη s t a b c d)
  apply nz_through hz hM
  simp only [ηThrough, Mat.adj] at h1 h2 h3 h4 ⊢
  refine ⟨by grind, by grind, by grind, by grind⟩

/-- **Theorem K (planes).**  For every prime p ≡ 3 (mod 4) with p > 2³⁰ whose exceptional lines
lie in no plane, and every valid key with the slice facts: no plane W has every state that the
round sends into W inside a plane.  So no round maps a plane onto a plane. -/
theorem round_no_plane (hp : 2 ^ 30 < p) {K : Key p} (hK : K.Valid) (hX : Slices K)
    (hexc : ExcOK p) {w₀ w₁ w₂ : St p} (hw : Indep w₁ w₂) {η₁ η₂ : St p} (hη : Indep η₁ η₂)
    {e₁ e₂ : F} (h : ∀ x, (∃ s t, round K x = pl w₀ w₁ w₂ s t) → dot η₁ x = e₁ ∧ dot η₂ x = e₂) :
    False := by
  have hra : K.ra ≠ 0 := hK.toLin.ra_ne_zero
  have hrd : K.rd ≠ 0 := fun h0 => by
    have := hK.rot; rw [h0] at this; exact Modulus.one_ne_zero (p := p) (by grind)
  let rv : St p → St p := fun w => ⟨w.a * K.rd, w.b, w.c, w.d * K.ra⟩
  have hw' : Indep (rv w₁) (rv w₂) := by
    intro s t ha hb hc hd
    apply hw s t _ hb hc _
    · exact cancelL hrd (by simp only [rv] at ha; grind)
    · exact cancelL hra (by simp only [rv] at hd; grind)
  apply core_no_plane hp hX hexc hw' (indep_through hη hK.det) (e₁ := e₁) (e₂ := e₂)
    (w₀ := rv w₀)
  intro s t
  have hrot : rotStepInv K (pl w₀ w₁ w₂ s t) = pl (rv w₀) (rv w₁) (rv w₂) s t := by
    simp only [rotStepInv, pl, rv, St.mk.injEq]; refine ⟨by grind, trivial, trivial, by grind⟩
  have hround := round_right_inv hK (pl w₀ w₁ w₂ s t)
  simp only [roundInv, hrot] at hround
  have := h _ ⟨s, t, hround⟩
  rw [dot_sl2, dot_sl2] at this
  exact this


/-! ## MonsterHash v1.0 -/

theorem absHalf_le (x : Fin p) : absHalf x ≤ p / 2 := by
  have hx := x.isLt
  have ho := p_odd (p := p)
  unfold absHalf; split <;> omega

/-- **The exceptional lines at 2¹²⁷ − 1.**  There are two, with d = 0 and a ∈ {1, −2}; the kernel
finds four points on each whose differences have nonzero determinant.  With d · 744 = −1 there is
none: the required |a − m| would exceed m. -/
theorem excOK_127 : ExcOK P127 := by
  intro a₀ d₀ hd hE η₁ η₂ e₁ e₂ hη h
  obtain ⟨-, hv⟩ := hE
  have hs : sgn (-1 : Fin P127) = 1 := by decide
  have key : Fin.ofNat P127 (absHalf a₀) = mid P127 - 1 - d₀ := by
    rw [ofNat_absHalf]
    have hm := two_mid (p := P127)
    simp only [v3, sig, hs, ctr_def] at hv ⊢
    grind
  have hval : (Fin.ofNat P127 (absHalf a₀)).val = absHalf a₀ :=
    val_ofNat_lt (by have := absHalf_le a₀; have : P127 / 2 < P127 := by decide
                     omega)
  rcases hd with rfl | hd
  · have hm1 : (mid P127 - 1 - 0 : Fin P127).val = P127 / 2 - 1 := by decide
    have ha : absHalf a₀ = P127 / 2 - 1 := by rw [← hval, key, hm1]
    have hcases : a₀ = 1 ∨ a₀ = -2 := by
      have hlt := a₀.isLt
      have ho := p_odd (p := P127)
      unfold absHalf at ha
      split at ha
      · right; apply Fin.ext
        have : (-2 : Fin P127).val = P127 - 2 := by decide
        rw [this]; omega
      · left; apply Fin.ext
        have : (1 : Fin P127).val = 1 := by decide
        rw [this]; omega
    rcases hcases with rfl | rfl
    · exact plane_kill hη (P₀ := feistel4Inv ⟨1, -1, mid P127 - 6, 0⟩)
        (P₁ := feistel4Inv ⟨1, -1, mid P127 - 5, 0⟩) (P₂ := feistel4Inv ⟨1, -1, mid P127 - 4, 0⟩)
        (P₃ := feistel4Inv ⟨1, -1, mid P127 + 4, 0⟩) (by decide +kernel) (by decide +kernel)
        (h _) (h _) (h _) (h _)
    · exact plane_kill hη (P₀ := feistel4Inv ⟨-2, -1, mid P127 - 6, 0⟩)
        (P₁ := feistel4Inv ⟨-2, -1, mid P127 - 5, 0⟩) (P₂ := feistel4Inv ⟨-2, -1, mid P127 - 4, 0⟩)
        (P₃ := feistel4Inv ⟨-2, -1, mid P127, 0⟩) (by decide +kernel) (by decide +kernel)
        (h _) (h _) (h _) (h _)
  · have hinv : (744 : Fin P127) * 9376059841235535619622553027353828407 = 1 := by decide
    have hd0 : d₀ = -9376059841235535619622553027353828407 := by
      calc d₀ = d₀ * ((744 : Fin P127) * 9376059841235535619622553027353828407) := by
            rw [hinv]; grind
        _ = (d₀ * 744) * 9376059841235535619622553027353828407 := by grind
        _ = -9376059841235535619622553027353828407 := by rw [hd]; grind
    subst hd0
    have hR : (mid P127 - 1 - -9376059841235535619622553027353828407 : Fin P127).val =
        94446651571470151485466204885295881269 := by decide
    rw [key, hR] at hval
    have := absHalf_le a₀
    have : P127 / 2 < 94446651571470151485466204885295881269 := by decide
    omega

/-- **Theorem K for MonsterHash v1.0, planes.**  No round of the v1.0 permutation maps a plane
onto a plane: the states it sends into a plane never all lie in a plane. -/
theorem v10_round_no_plane (i : Nat) {w₀ w₁ w₂ : St P127} (hw : Indep w₁ w₂)
    {η₁ η₂ : St P127} (hη : Indep η₁ η₂) {e₁ e₂ : Fin P127}
    (h : ∀ x, (∃ s t, round (V10.key i) x = pl w₀ w₁ w₂ s t) → dot η₁ x = e₁ ∧ dot η₂ x = e₂) :
    False :=
  round_no_plane (by decide) (V10.key_valid i) (slices_key127 _ _) excOK_127 hw hη h

end MonsterHash.Shape
