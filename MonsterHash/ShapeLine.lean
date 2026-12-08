/-
Theorem K, lines: the forward direction.

A line W in the cross-mix's output has a nonzero functional of a′ and c′ alone that is constant
on it, and a′ and c′ need no XOR.  So if a round mapped a line V onto a line, some
ν·a′ + μ·(c′ − 143·a′) would be constant along V after the SL(2) step, four Feistel steps and the
cross-mix.  Here the line runs forward.

With each fold's sign fixed, write R − m as a polynomial with coefficients in 𝔽ₚ[i]: a Feistel
step squares it, or squares and conjugates it, and adds lower-degree terms.  Along a line whose
(c, d)-direction ζ is nonzero, R₄ − m has degree 16 with top coefficient ζ¹⁶ up to conjugation,
and R₃ − m has degree 8 with top ζ⁸.  Then a′ has exact degree 32 (top −Im(ζ¹⁶)²) and
c′ − 143·a′ exact degree 24 (top 2σ·Im(ζ⁸)·Im(ζ¹⁶)), once Im(ζ¹⁶) ≠ 0.  When (c, d) is fixed
along the line, the same holds one step later: degrees 16 and 12, once Im(η⁸) ≠ 0 for the
(a, b)-direction η.

The directions excluded are the *special* ones: ζ¹⁶ ∈ 𝔽ₚ (16 slopes when 16 ∣ p + 1), or ζ = 0
and η⁸ ∈ 𝔽ₚ (8 slopes).  `round_no_line_generic` proves that no round maps any other line onto
a line, for every prime p ≡ 3 (mod 4) above 1024.
-/
import MonsterHash.ShapePlane

namespace MonsterHash.Shape
open MonsterHash MonsterHash.Fold MonsterHash.Round MonsterHash.Poly MonsterHash.PolyAlg

set_option linter.unusedSectionVars false

variable {p : Nat} [NeZero p] [Modulus p]
local notation "F" => Fin p

/-! ## One forward Feistel step on polynomials, with the fold's sign fixed -/

/-- The forward Feistel step's new right half, from L = l and R = r: `l + F(r)`, with the
fold's quadrant sign fixed to `σ`. -/
def fwdP (σ : F) (l r : List F × List F) : List F × List F :=
  (padd (padd l.1 r.1) (psub (pmul (cs r.1) (cs r.1)) (pmul (cs r.2) (cs r.2))),
   padd (padd l.2 r.2) (pmul (pscale (2 * σ) (cs r.1)) (cs r.2)))

/-- Where the sign is right, the polynomial step is the Feistel step. -/
theorem fwd_eval (l r : List F × List F) (t : F) :
    feistelRound ⟨peval l.1 t, peval l.2 t, peval r.1 t, peval r.2 t⟩ =
      ⟨peval r.1 t, peval r.2 t, peval (fwdP (sig (peval r.1 t, peval r.2 t)) l r).1 t,
        peval (fwdP (sig (peval r.1 t, peval r.2 t)) l r).2 t⟩ := by
  simp only [feistelRound, fwdP, bsFold_fst, bsFold_snd, sig, peval_padd, peval_psub, peval_pmul,
    peval_pscale, peval_cs, St.mk.injEq]
  refine ⟨trivial, trivial, ?_, ?_⟩ <;> grind

/-- Four forward steps from (L, R) = (h₀, h₁) with signs σ₁, σ₂, σ₃, σ₄: the pair (L₄, R₄). -/
def fwd4 (σ₁ σ₂ σ₃ σ₄ : F) (h₀ h₁ : List F × List F) : (List F × List F) × (List F × List F) :=
  let h₂ := fwdP σ₁ h₀ h₁
  let h₃ := fwdP σ₂ h₁ h₂
  let h₄ := fwdP σ₃ h₂ h₃
  (h₄, fwdP σ₄ h₃ h₄)

theorem fwd4_eval (h₀ h₁ : List F × List F) (t : F) :
    ∃ σ₁ σ₂ σ₃ σ₄ : F, (σ₁ = 1 ∨ σ₁ = -1) ∧ (σ₂ = 1 ∨ σ₂ = -1) ∧ (σ₃ = 1 ∨ σ₃ = -1) ∧
      (σ₄ = 1 ∨ σ₄ = -1) ∧
      feistel4 ⟨peval h₀.1 t, peval h₀.2 t, peval h₁.1 t, peval h₁.2 t⟩ =
        ⟨peval (fwd4 σ₁ σ₂ σ₃ σ₄ h₀ h₁).1.1 t, peval (fwd4 σ₁ σ₂ σ₃ σ₄ h₀ h₁).1.2 t,
          peval (fwd4 σ₁ σ₂ σ₃ σ₄ h₀ h₁).2.1 t, peval (fwd4 σ₁ σ₂ σ₃ σ₄ h₀ h₁).2.2 t⟩ := by
  let σ₁ := sig (peval h₁.1 t, peval h₁.2 t)
  let h₂ := fwdP σ₁ h₀ h₁
  let σ₂ := sig (peval h₂.1 t, peval h₂.2 t)
  let h₃ := fwdP σ₂ h₁ h₂
  let σ₃ := sig (peval h₃.1 t, peval h₃.2 t)
  let h₄ := fwdP σ₃ h₂ h₃
  let σ₄ := sig (peval h₄.1 t, peval h₄.2 t)
  refine ⟨σ₁, σ₂, σ₃, σ₄, sig_cases _, sig_cases _, sig_cases _, sig_cases _, ?_⟩
  simp only [feistel4]
  rw [fwd_eval h₀ h₁ t, fwd_eval h₁ h₂ t, fwd_eval h₂ h₃ t, fwd_eval h₃ h₄ t]
  rfl

/-! ## The cross-mix's XOR-free half on polynomials -/

/-- a′ = a + 196883·c + F₁(b, d), from (a, b) = l and (c, d) = r. -/
def apP (l r : List F × List F) : List F :=
  padd (padd l.1 (pscale 196883 r.1))
    (padd (psub (pmul (cs l.2) (cs l.2)) (pmul (cs r.2) (cs r.2))) l.2)

/-- c′ − 143·a′ = c + F₂(b, d), with the cross-mix fold's sign fixed to `σ`. -/
def gP (σ : F) (l r : List F × List F) : List F :=
  padd r.1 (padd (pmul (pscale (2 * σ) (cs l.2)) (cs r.2)) r.2)

theorem cm_eval (K : Key p) (l r : List F × List F) (t : F) :
    (crossMix K ⟨peval l.1 t, peval l.2 t, peval r.1 t, peval r.2 t⟩).a = peval (apP l r) t ∧
      (crossMix K ⟨peval l.1 t, peval l.2 t, peval r.1 t, peval r.2 t⟩).c -
          (crossMix K ⟨peval l.1 t, peval l.2 t, peval r.1 t, peval r.2 t⟩).a * 143 =
        peval (gP (sig (peval l.2 t, peval r.2 t)) l r) t := by
  simp only [crossMix, apP, gP, bsFold_fst, bsFold_snd, sig, peval_padd, peval_psub, peval_pmul,
    peval_pscale, peval_cs]
  refine ⟨?_, ?_⟩ <;> grind

/-! ## Top coefficients through a forward step

`Top q n x`: q has degree at most n and its coefficient of tⁿ is x (possibly 0).  For R − m we
track both coordinates, so its top coefficient is a point of 𝔽ₚ[i]. -/

/-- Degree at most `n`, with coefficient `x` at `tⁿ`. -/
structure Top (q : List F) (n : Nat) (x : F) : Prop where
  deg : DegLe q n
  top : coeff q n = x

theorem Top.exact {q : List F} {n : Nat} {x : F} (h : Top q n x) (hx : x ≠ 0) : Exact q n :=
  ⟨h.deg, by rw [h.top]; exact hx⟩

theorem top_pmul {q r : List F} {n m : Nat} {x y : F} (hq : Top q n x) (hr : Top r m y) :
    Top (pmul q r) (n + m) (x * y) := by
  obtain ⟨h1, h2⟩ := pmul_top q r n m hq.deg hr.deg
  exact ⟨h1, by rw [h2, hq.top, hr.top]⟩

theorem top_psub {q r : List F} {n : Nat} {x y : F} (hq : Top q n x) (hr : Top r n y) :
    Top (psub q r) n (x - y) :=
  ⟨hq.deg.sub hr.deg, by rw [coeff_psub, hq.top, hr.top]⟩

theorem top_pscale {q : List F} {n : Nat} {x : F} (c : F) (hq : Top q n x) :
    Top (pscale c q) n (c * x) :=
  ⟨hq.deg.scale c, by rw [coeff_pscale, hq.top]⟩

theorem top_low_add {q r : List F} {n m : Nat} {x : F} (hq : DegLe q m) (hr : Top r n x)
    (h : m < n) : Top (padd q r) n x :=
  ⟨(hq.mono (by omega)).add hr.deg, by rw [coeff_padd, hq n h, hr.top]; grind⟩

theorem top_cs {q : List F} {n : Nat} {x : F} (hn : 1 ≤ n) (h : Top q n x) : Top (cs q) n x := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  exact ⟨h.deg.sub_const _, by simp only [cs]; rw [coeff_sub_const_succ, h.top]⟩

/-- The fold's square with sign σ on a top coefficient: `(x² − y², 2σxy)`. -/
def sqs (σ : F) (z : F × F) : F × F := (z.1 * z.1 - z.2 * z.2, 2 * σ * z.1 * z.2)

/-- **One forward step.**  If R − m has degree n ≥ 1 with top coefficient z ∈ 𝔽ₚ[i] and L has
degree below 2n, the new R − m has degree 2n with top coefficient `sqs σ z`. -/
theorem fwd_top (σ : F) {l r : List F × List F} {n a : Nat} {z : F × F} (hn : 1 ≤ n)
    (hx : Top (cs r.1) n z.1) (hy : Top (cs r.2) n z.2) (hl1 : DegLe l.1 a) (hl2 : DegLe l.2 a)
    (ha : a < 2 * n) :
    Top (cs (fwdP σ l r).1) (2 * n) (sqs σ z).1 ∧ Top (cs (fwdP σ l r).2) (2 * n) (sqs σ z).2 := by
  have r1 : DegLe r.1 n := DegLe.of_sub_const hx.deg
  have r2 : DegLe r.2 n := DegLe.of_sub_const hy.deg
  have e : 2 * n = n + n := by omega
  have L1 : DegLe (padd l.1 r.1) (2 * n - 1) := (hl1.mono (by omega)).add (r1.mono (by omega))
  have L2 : DegLe (padd l.2 r.2) (2 * n - 1) := (hl2.mono (by omega)).add (r2.mono (by omega))
  have G1 : Top (psub (pmul (cs r.1) (cs r.1)) (pmul (cs r.2) (cs r.2))) (2 * n)
      (z.1 * z.1 - z.2 * z.2) := by
    rw [e]; exact top_psub (top_pmul hx hx) (top_pmul hy hy)
  have G2 : Top (pmul (pscale (2 * σ) (cs r.1)) (cs r.2)) (2 * n) (2 * σ * z.1 * z.2) := by
    rw [e]; have := top_pmul (top_pscale (2 * σ) hx) hy
    rw [show 2 * σ * z.1 * z.2 = 2 * σ * z.1 * z.2 from rfl]; grind
  refine ⟨top_cs (by omega) (top_low_add L1 G1 (by omega)),
    top_cs (by omega) (top_low_add L2 G2 (by omega))⟩

theorem top_add_low {q r : List F} {n m : Nat} {x : F} (hq : Top q n x) (hr : DegLe r m)
    (h : m < n) : Top (padd q r) n x :=
  ⟨hq.deg.add (hr.mono (by omega)), by rw [coeff_padd, hr n h, hq.top]; grind⟩

theorem top_lin (a d : F) : Top [a, d] 1 d :=
  ⟨degLe_lin a d, by rw [coeff_cons_succ, coeff_cons_zero]⟩

theorem degLe_lin0 (a : F) : DegLe [a, (0 : F)] 0 := (lin_isC a).deg

/-- **A step from a constant R.**  If R is constant and L − m has degree 1 with top coefficient z,
the new R − m has degree 1 with top coefficient z. -/
theorem fwd_top_const (σ : F) {l r : List F × List F} {z : F × F} (hl1 : Top l.1 1 z.1)
    (hl2 : Top l.2 1 z.2) (hr1 : DegLe r.1 0) (hr2 : DegLe r.2 0) :
    Top (cs (fwdP σ l r).1) 1 z.1 ∧ Top (cs (fwdP σ l r).2) 1 z.2 := by
  have c1 : DegLe (cs r.1) 0 := hr1.sub_const _
  have c2 : DegLe (cs r.2) 0 := hr2.sub_const _
  have G1 : DegLe (psub (pmul (cs r.1) (cs r.1)) (pmul (cs r.2) (cs r.2))) 0 :=
    (c1.mul c1).sub (c2.mul c2)
  have G2 : DegLe (pmul (pscale (2 * σ) (cs r.1)) (cs r.2)) 0 := (c1.scale _).mul c2
  exact ⟨top_cs (Nat.le_refl _) (top_add_low (top_add_low hl1 hr1 (by omega)) G1 (by omega)),
    top_cs (Nat.le_refl _) (top_add_low (top_add_low hl2 hr2 (by omega)) G2 (by omega))⟩

/-! ## Four steps along a line -/

/-- **Moving R.**  Along the line (a₀ + t·ua, b₀ + t·ub, c₀ + t·uc, d₀ + t·ud), after four steps
L₄ − m has degree 8 and R₄ − m degree 16, with top coefficients A₃ and A₄ = sqs σ₄ A₃. -/
theorem fwd4_topA (σ₁ σ₂ σ₃ σ₄ a₀ ua b₀ ub c₀ uc d₀ ud : F) :
    Top (cs (fwd4 σ₁ σ₂ σ₃ σ₄ ([a₀, ua], [b₀, ub]) ([c₀, uc], [d₀, ud])).1.1) 8
        (sqs σ₃ (sqs σ₂ (sqs σ₁ (uc, ud)))).1 ∧
      Top (cs (fwd4 σ₁ σ₂ σ₃ σ₄ ([a₀, ua], [b₀, ub]) ([c₀, uc], [d₀, ud])).1.2) 8
        (sqs σ₃ (sqs σ₂ (sqs σ₁ (uc, ud)))).2 ∧
      Top (cs (fwd4 σ₁ σ₂ σ₃ σ₄ ([a₀, ua], [b₀, ub]) ([c₀, uc], [d₀, ud])).2.1) 16
        (sqs σ₄ (sqs σ₃ (sqs σ₂ (sqs σ₁ (uc, ud))))).1 ∧
      Top (cs (fwd4 σ₁ σ₂ σ₃ σ₄ ([a₀, ua], [b₀, ub]) ([c₀, uc], [d₀, ud])).2.2) 16
        (sqs σ₄ (sqs σ₃ (sqs σ₂ (sqs σ₁ (uc, ud))))).2 := by
  let h₀ : List F × List F := ([a₀, ua], [b₀, ub])
  let h₁ : List F × List F := ([c₀, uc], [d₀, ud])
  let h₂ := fwdP σ₁ h₀ h₁
  let h₃ := fwdP σ₂ h₁ h₂
  let h₄ := fwdP σ₃ h₂ h₃
  have t1a : Top (cs h₁.1) 1 (uc, ud).1 := top_cs (Nat.le_refl _) (top_lin c₀ uc)
  have t1b : Top (cs h₁.2) 1 (uc, ud).2 := top_cs (Nat.le_refl _) (top_lin d₀ ud)
  obtain ⟨t2a, t2b⟩ := fwd_top σ₁ (l := h₀) (Nat.le_refl _) t1a t1b (degLe_lin a₀ ua) (degLe_lin b₀ ub)
    (by omega)
  obtain ⟨t3a, t3b⟩ := fwd_top σ₂ (l := h₁) (n := 2 * 1) (by omega) t2a t2b (degLe_lin c₀ uc)
    (degLe_lin d₀ ud) (by omega)
  obtain ⟨t4a, t4b⟩ := fwd_top σ₃ (l := h₂) (n := 2 * (2 * 1)) (by omega) t3a t3b
    (DegLe.of_sub_const t2a.deg) (DegLe.of_sub_const t2b.deg) (by omega)
  obtain ⟨t5a, t5b⟩ := fwd_top σ₄ (l := h₃) (n := 2 * (2 * (2 * 1))) (by omega) t4a t4b
    (DegLe.of_sub_const t3a.deg) (DegLe.of_sub_const t3b.deg) (by omega)
  exact ⟨t4a, t4b, t5a, t5b⟩

/-- **Fixed R.**  Along (a₀ + t·ua, b₀ + t·ub, c₀, d₀), the first step gives R₁ − m of degree 1
with top (ua, ub); after three more, L₄ − m has degree 4 and R₄ − m degree 8. -/
theorem fwd4_topB (σ₁ σ₂ σ₃ σ₄ a₀ ua b₀ ub c₀ d₀ : F) :
    Top (cs (fwd4 σ₁ σ₂ σ₃ σ₄ ([a₀, ua], [b₀, ub]) ([c₀, 0], [d₀, 0])).1.1) 4
        (sqs σ₃ (sqs σ₂ (ua, ub))).1 ∧
      Top (cs (fwd4 σ₁ σ₂ σ₃ σ₄ ([a₀, ua], [b₀, ub]) ([c₀, 0], [d₀, 0])).1.2) 4
        (sqs σ₃ (sqs σ₂ (ua, ub))).2 ∧
      Top (cs (fwd4 σ₁ σ₂ σ₃ σ₄ ([a₀, ua], [b₀, ub]) ([c₀, 0], [d₀, 0])).2.1) 8
        (sqs σ₄ (sqs σ₃ (sqs σ₂ (ua, ub)))).1 ∧
      Top (cs (fwd4 σ₁ σ₂ σ₃ σ₄ ([a₀, ua], [b₀, ub]) ([c₀, 0], [d₀, 0])).2.2) 8
        (sqs σ₄ (sqs σ₃ (sqs σ₂ (ua, ub)))).2 := by
  let h₀ : List F × List F := ([a₀, ua], [b₀, ub])
  let h₁ : List F × List F := ([c₀, 0], [d₀, 0])
  let h₂ := fwdP σ₁ h₀ h₁
  let h₃ := fwdP σ₂ h₁ h₂
  let h₄ := fwdP σ₃ h₂ h₃
  obtain ⟨t2a, t2b⟩ := fwd_top_const σ₁ (l := h₀) (r := h₁) (z := (ua, ub)) (top_lin a₀ ua)
    (top_lin b₀ ub) (degLe_lin0 c₀) (degLe_lin0 d₀)
  obtain ⟨t3a, t3b⟩ := fwd_top σ₂ (l := h₁) (n := 1) (Nat.le_refl _) t2a t2b (degLe_lin0 c₀)
    (degLe_lin0 d₀) (by omega)
  obtain ⟨t4a, t4b⟩ := fwd_top σ₃ (l := h₂) (n := 2 * 1) (by omega) t3a t3b
    (DegLe.of_sub_const t2a.deg) (DegLe.of_sub_const t2b.deg) (by omega)
  obtain ⟨t5a, t5b⟩ := fwd_top σ₄ (l := h₃) (n := 2 * (2 * 1)) (by omega) t4a t4b
    (DegLe.of_sub_const t3a.deg) (DegLe.of_sub_const t3b.deg) (by omega)
  exact ⟨t4a, t4b, t5a, t5b⟩

/-! ## Exact degrees of a′ and c′ − 143·a′ -/

/-- If L − m has degree n with imaginary top y₃ ≠ 0 and R − m degree 2n with imaginary top
y₄ ≠ 0, then a′ has exact degree 4n and c′ − 143·a′ exact degree 3n. -/
theorem ag_exact {L R : List F × List F} {n : Nat} {x₃ y₃ x₄ y₄ : F} (hn : 1 ≤ n)
    (h3a : Top (cs L.1) n x₃) (h3b : Top (cs L.2) n y₃) (h4a : Top (cs R.1) (2 * n) x₄)
    (h4b : Top (cs R.2) (2 * n) y₄) (hy3 : y₃ ≠ 0) (hy4 : y₄ ≠ 0) {σ : F}
    (hσ : σ = 1 ∨ σ = -1) : Exact (apP L R) (4 * n) ∧ Exact (gP σ L R) (3 * n) := by
  have R2 : Exact (cs R.2) (2 * n) := h4b.exact hy4
  have L2 : Exact (cs L.2) n := h3b.exact hy3
  have dL1 : DegLe L.1 n := DegLe.of_sub_const h3a.deg
  have dL2 : DegLe L.2 n := DegLe.of_sub_const h3b.deg
  have dR1 : DegLe R.1 (2 * n) := DegLe.of_sub_const h4a.deg
  have dR2 : DegLe R.2 (2 * n) := DegLe.of_sub_const h4b.deg
  have e4 : 4 * n = 2 * n + 2 * n := by omega
  have e3 : 3 * n = n + 2 * n := by omega
  refine ⟨?_, ?_⟩
  · have RR : Exact (pmul (cs R.2) (cs R.2)) (4 * n) := by rw [e4]; exact Exact.mul R2 R2
    have LL : DegLe (pmul (cs L.2) (cs L.2)) (2 * n) := by
      have := L2.deg.mul L2.deg; rwa [show n + n = 2 * n by omega] at this
    have inner : Exact (padd (psub (pmul (cs L.2) (cs L.2)) (pmul (cs R.2) (cs R.2))) L.2) (4 * n) :=
      Exact.add_low (Exact.low_sub LL RR (by omega)) dL2 (by omega)
    exact Exact.low_add ((dL1.mono (by omega)).add (dR1.scale _)) inner (by omega)
  · have prod : Exact (pmul (pscale (2 * σ) (cs L.2)) (cs R.2)) (3 * n) := by
      rw [e3]; exact Exact.mul (Exact.scale (two_sig_ne hσ) L2) R2
    exact Exact.low_add dR1 (Exact.add_low prod dR2 (by omega)) (by omega)

/-- `ν·P + μ·Q − e`. -/
def lin2 (ν μ e : F) (P Q : List F) : List F := padd (padd (pscale ν P) (pscale μ Q)) (pC (-e))

theorem peval_lin2 (ν μ e : F) (P Q : List F) (t : F) :
    peval (lin2 ν μ e P Q) t = ν * peval P t + μ * peval Q t - e := by
  simp only [lin2, peval_padd, peval_pscale, peval_pC]; grind

theorem lin2_exact {P Q : List F} {n m : Nat} (hP : Exact P n) (hQ : Exact Q m) (hmn : m < n)
    (hm : 1 ≤ m) {ν μ e : F} (hνμ : ¬(ν = 0 ∧ μ = 0)) :
    ∃ d, 1 ≤ d ∧ d ≤ n ∧ Exact (lin2 ν μ e P Q) d := by
  have hc : DegLe (pC (-e)) 0 := degLe_pC _
  by_cases hν : ν = 0
  · subst hν
    have hμ : μ ≠ 0 := fun h => hνμ ⟨rfl, h⟩
    refine ⟨m, hm, by omega, ?_⟩
    exact Exact.add_low (Exact.low_add (degLe_scale_zero P) (hQ.scale hμ) (by omega)) hc
      (by omega)
  · refine ⟨n, by omega, Nat.le_refl _, ?_⟩
    exact Exact.add_low (Exact.add_low (hP.scale hν) (hQ.deg.scale μ) hmn) hc (by omega)

/-! ## Signs do not change whether the imaginary top vanishes -/

/-- Squaring with σ = 1: `z ↦ z²` in 𝔽ₚ[i]. -/
def sq1 (z : F × F) : F × F := sqs 1 z

/-- `z ↦ z^(2^k)` in 𝔽ₚ[i]. -/
def sq1n : Nat → F × F → F × F
  | 0, z => z
  | k + 1, z => sq1 (sq1n k z)

theorem pm_mul {σ s : F} (hσ : σ = 1 ∨ σ = -1) (hs : s = 1 ∨ s = -1) :
    σ * s = 1 ∨ σ * s = -1 := by
  rcases hσ with rfl | rfl <;> rcases hs with rfl | rfl <;> grind

theorem pm_ne {s y : F} (hs : s = 1 ∨ s = -1) (hy : y ≠ 0) : s * y ≠ 0 := by
  rcases hs with rfl | rfl
  · grind
  · intro h; exact hy (by grind)

/-- With σ, s = ±1, squaring with sign σ the point (x, s·y) gives (Re z², σs·Im z²). -/
theorem sqs_pm {σ s : F} (hσ : σ = 1 ∨ σ = -1) (hs : s = 1 ∨ s = -1) (z : F × F) :
    sqs σ (z.1, s * z.2) = ((sq1 z).1, (σ * s) * (sq1 z).2) := by
  simp only [sqs, sq1, Prod.mk.injEq]
  rcases hσ with rfl | rfl <;> rcases hs with rfl | rfl <;> refine ⟨?_, ?_⟩ <;> grind

/-- Four squarings with any signs: the imaginary part is ± that of z¹⁶, and after three ± that of
z⁸. -/
theorem sqs4_im {σ₁ σ₂ σ₃ σ₄ : F} (h₁ : σ₁ = 1 ∨ σ₁ = -1) (h₂ : σ₂ = 1 ∨ σ₂ = -1)
    (h₃ : σ₃ = 1 ∨ σ₃ = -1) (h₄ : σ₄ = 1 ∨ σ₄ = -1) (z : F × F) :
    (∃ s, (s = 1 ∨ s = -1) ∧ (sqs σ₃ (sqs σ₂ (sqs σ₁ z))).2 = s * (sq1n 3 z).2) ∧
      (∃ s, (s = 1 ∨ s = -1) ∧ (sqs σ₄ (sqs σ₃ (sqs σ₂ (sqs σ₁ z)))).2 = s * (sq1n 4 z).2) := by
  have e0 : z = (z.1, 1 * z.2) := Prod.ext rfl (by show z.2 = 1 * z.2; grind)
  have k1 : sqs σ₁ z = ((sq1n 1 z).1, (σ₁ * 1) * (sq1n 1 z).2) := by
    conv => lhs; rw [e0]
    rw [sqs_pm h₁ (Or.inl rfl)]; rfl
  have s1 := pm_mul h₁ (Or.inl rfl)
  have k2 : sqs σ₂ (sqs σ₁ z) = ((sq1n 2 z).1, (σ₂ * (σ₁ * 1)) * (sq1n 2 z).2) := by
    rw [k1, sqs_pm h₂ s1]; rfl
  have s2 := pm_mul h₂ s1
  have k3 : sqs σ₃ (sqs σ₂ (sqs σ₁ z)) =
      ((sq1n 3 z).1, (σ₃ * (σ₂ * (σ₁ * 1))) * (sq1n 3 z).2) := by
    rw [k2, sqs_pm h₃ s2]; rfl
  have s3 := pm_mul h₃ s2
  have k4 : sqs σ₄ (sqs σ₃ (sqs σ₂ (sqs σ₁ z))) =
      ((sq1n 4 z).1, (σ₄ * (σ₃ * (σ₂ * (σ₁ * 1)))) * (sq1n 4 z).2) := by
    rw [k3, sqs_pm h₄ s3]; rfl
  exact ⟨⟨_, s3, by rw [k3]⟩, ⟨_, pm_mul h₄ s3, by rw [k4]⟩⟩

/-- Three squarings: ± the imaginary part of z⁸, and after two ± that of z⁴. -/
theorem sqs3_im {σ₂ σ₃ σ₄ : F} (h₂ : σ₂ = 1 ∨ σ₂ = -1) (h₃ : σ₃ = 1 ∨ σ₃ = -1)
    (h₄ : σ₄ = 1 ∨ σ₄ = -1) (z : F × F) :
    (∃ s, (s = 1 ∨ s = -1) ∧ (sqs σ₃ (sqs σ₂ z)).2 = s * (sq1n 2 z).2) ∧
      (∃ s, (s = 1 ∨ s = -1) ∧ (sqs σ₄ (sqs σ₃ (sqs σ₂ z))).2 = s * (sq1n 3 z).2) := by
  have e0 : z = (z.1, 1 * z.2) := Prod.ext rfl (by show z.2 = 1 * z.2; grind)
  have k1 : sqs σ₂ z = ((sq1n 1 z).1, (σ₂ * 1) * (sq1n 1 z).2) := by
    conv => lhs; rw [e0]
    rw [sqs_pm h₂ (Or.inl rfl)]; rfl
  have s1 := pm_mul h₂ (Or.inl rfl)
  have k2 : sqs σ₃ (sqs σ₂ z) = ((sq1n 2 z).1, (σ₃ * (σ₂ * 1)) * (sq1n 2 z).2) := by
    rw [k1, sqs_pm h₃ s1]; rfl
  have s2 := pm_mul h₃ s1
  have k3 : sqs σ₄ (sqs σ₃ (sqs σ₂ z)) =
      ((sq1n 3 z).1, (σ₄ * (σ₃ * (σ₂ * 1))) * (sq1n 3 z).2) := by
    rw [k2, sqs_pm h₄ s2]; rfl
  exact ⟨⟨_, s2, by rw [k2]⟩, ⟨_, pm_mul h₄ s2, by rw [k3]⟩⟩

/-- If z^(2^(k+1)) is not real, neither is z^(2^k). -/
theorem sq1n_im_prev {k : Nat} {z : F × F} (h : (sq1n (k + 1) z).2 ≠ 0) : (sq1n k z).2 ≠ 0 := by
  intro h0; apply h
  simp only [sq1n, sq1, sqs, h0]; grind

/-! ## No generic line keeps ν·a′ + μ·(c′ − 143·a′) constant -/

/-- The directions handled here: the (c, d)-direction ζ has ζ¹⁶ ∉ 𝔽ₚ, or ζ = 0 and the
(a, b)-direction η has η⁸ ∉ 𝔽ₚ. -/
def GenericDir (u : St p) : Prop :=
  (sq1n 4 (u.c, u.d)).2 ≠ 0 ∨ (u.c = 0 ∧ u.d = 0 ∧ (sq1n 3 (u.a, u.b)).2 ≠ 0)

/-- The line's left half (a, b) as polynomials. -/
def lh0 (x₀ u : St p) : List F × List F := ([x₀.a, u.a], [x₀.b, u.b])
/-- The line's right half (c, d) as polynomials. -/
def lh1 (x₀ u : St p) : List F × List F := ([x₀.c, u.c], [x₀.d, u.d])

theorem ln_eval (x₀ u : St p) (t : F) :
    ln x₀ u t = ⟨peval (lh0 x₀ u).1 t, peval (lh0 x₀ u).2 t, peval (lh1 x₀ u).1 t,
      peval (lh1 x₀ u).2 t⟩ := by
  simp only [ln, lh0, lh1, peval_lin]

/-- ν·a′ + μ·(c′ − 143·a′) − e along the line, with all five signs fixed. -/
def lineQ (ν μ e : F) (x₀ u : St p) (σ₁ σ₂ σ₃ σ₄ σ₅ : F) : List F :=
  lin2 ν μ e (apP (fwd4 σ₁ σ₂ σ₃ σ₄ (lh0 x₀ u) (lh1 x₀ u)).1 (fwd4 σ₁ σ₂ σ₃ σ₄ (lh0 x₀ u) (lh1 x₀ u)).2)
    (gP σ₅ (fwd4 σ₁ σ₂ σ₃ σ₄ (lh0 x₀ u) (lh1 x₀ u)).1 (fwd4 σ₁ σ₂ σ₃ σ₄ (lh0 x₀ u) (lh1 x₀ u)).2)

/-- For a generic direction, every sign pattern gives a polynomial of exact degree between 1
and 32. -/
theorem lineQ_exact {x₀ u : St p} (hu : GenericDir u) {ν μ e : F} (hνμ : ¬(ν = 0 ∧ μ = 0))
    {σ₁ σ₂ σ₃ σ₄ σ₅ : F} (h₁ : σ₁ = 1 ∨ σ₁ = -1) (h₂ : σ₂ = 1 ∨ σ₂ = -1) (h₃ : σ₃ = 1 ∨ σ₃ = -1)
    (h₄ : σ₄ = 1 ∨ σ₄ = -1) (h₅ : σ₅ = 1 ∨ σ₅ = -1) :
    ∃ d, d ≤ 32 ∧ Exact (lineQ ν μ e x₀ u σ₁ σ₂ σ₃ σ₄ σ₅) d := by
  rcases hu with hA | ⟨hc, hd, hB⟩
  · obtain ⟨t3a, t3b, t4a, t4b⟩ := fwd4_topA σ₁ σ₂ σ₃ σ₄ x₀.a u.a x₀.b u.b x₀.c u.c x₀.d u.d
    obtain ⟨⟨s3, hs3, e3⟩, ⟨s4, hs4, e4⟩⟩ := sqs4_im h₁ h₂ h₃ h₄ (u.c, u.d)
    have y3 : (sqs σ₃ (sqs σ₂ (sqs σ₁ (u.c, u.d)))).2 ≠ 0 := by
      rw [e3]; exact pm_ne hs3 (sq1n_im_prev hA)
    have y4 : (sqs σ₄ (sqs σ₃ (sqs σ₂ (sqs σ₁ (u.c, u.d))))).2 ≠ 0 := by
      rw [e4]; exact pm_ne hs4 hA
    obtain ⟨ea, eg⟩ := ag_exact (n := 8) (by omega) t3a t3b t4a t4b y3 y4 h₅
    obtain ⟨d, _, hd2, hq⟩ := lin2_exact ea eg (by omega) (by omega) hνμ (e := e)
    exact ⟨d, by omega, hq⟩
  · have hu1 : lh1 x₀ u = ([x₀.c, 0], [x₀.d, 0]) := by simp only [lh1, hc, hd]
    obtain ⟨t3a, t3b, t4a, t4b⟩ := fwd4_topB σ₁ σ₂ σ₃ σ₄ x₀.a u.a x₀.b u.b x₀.c x₀.d
    obtain ⟨⟨s3, hs3, e3⟩, ⟨s4, hs4, e4⟩⟩ := sqs3_im h₂ h₃ h₄ (u.a, u.b)
    have y3 : (sqs σ₃ (sqs σ₂ (u.a, u.b))).2 ≠ 0 := by
      rw [e3]; exact pm_ne hs3 (sq1n_im_prev hB)
    have y4 : (sqs σ₄ (sqs σ₃ (sqs σ₂ (u.a, u.b)))).2 ≠ 0 := by
      rw [e4]; exact pm_ne hs4 hB
    obtain ⟨ea, eg⟩ := ag_exact (n := 4) (by omega) t3a t3b t4a t4b y3 y4 h₅
    obtain ⟨d, _, hd2, hq⟩ := lin2_exact ea eg (by omega) (by omega) hνμ (e := e)
    refine ⟨d, by omega, ?_⟩
    unfold lineQ; rw [hu1]; exact hq

/-- **The XOR-free core for lines.**  Along a line with a generic direction, no nonzero
ν·a′ + μ·(c′ − 143·a′) is constant after four Feistel steps and the cross-mix, once p > 1024:
32 sign patterns, each a nonzero polynomial of degree at most 32. -/
theorem line_core_generic (hp : 1024 < p) (K : Key p) {x₀ u : St p} (hu : GenericDir u)
    {ν μ e : F} (hνμ : ¬(ν = 0 ∧ μ = 0))
    (h : ∀ t, ν * (crossMix K (feistel4 (ln x₀ u t))).a +
      μ * ((crossMix K (feistel4 (ln x₀ u t))).c - (crossMix K (feistel4 (ln x₀ u t))).a * 143) =
        e) : False := by
  let T := both (fun σ₁ => both (fun σ₂ => both (fun σ₃ => both (fun σ₄ =>
    both (fun σ₅ => lineQ ν μ e x₀ u σ₁ σ₂ σ₃ σ₄ σ₅)))))
  obtain ⟨D, hD, hT⟩ : ∃ D, D ≤ 2 * (2 * (2 * (2 * (2 * 32)))) ∧ Exact T D :=
    Exact.both (fun σ₁ h₁ => Exact.both (fun σ₂ h₂ => Exact.both (fun σ₃ h₃ =>
      Exact.both (fun σ₄ h₄ => Exact.both (fun σ₅ h₅ =>
        lineQ_exact hu hνμ h₁ h₂ h₃ h₄ h₅)))))
  have hz : ∀ t, peval T t = 0 := by
    intro t
    obtain ⟨σ₁, σ₂, σ₃, σ₄, h₁, h₂, h₃, h₄, hev⟩ := fwd4_eval (lh0 x₀ u) (lh1 x₀ u) t
    have ht := h t
    rw [ln_eval, hev] at ht
    obtain ⟨ca, cg⟩ := cm_eval K (fwd4 σ₁ σ₂ σ₃ σ₄ (lh0 x₀ u) (lh1 x₀ u)).1
      (fwd4 σ₁ σ₂ σ₃ σ₄ (lh0 x₀ u) (lh1 x₀ u)).2 t
    rw [cg, ca] at ht
    have hq : peval (lineQ ν μ e x₀ u σ₁ σ₂ σ₃ σ₄
        (sig (peval (fwd4 σ₁ σ₂ σ₃ σ₄ (lh0 x₀ u) (lh1 x₀ u)).1.2 t,
          peval (fwd4 σ₁ σ₂ σ₃ σ₄ (lh0 x₀ u) (lh1 x₀ u)).2.2 t))) t = 0 := by
      simp only [lineQ, peval_lin2]; grind
    exact peval_both_zero h₁ (peval_both_zero h₂ (peval_both_zero h₃ (peval_both_zero h₄
      (peval_both_zero (sig_cases _) hq))))
  have := hT.p_le hz
  omega

/-! ## The round -/

theorem sl2_ln (M : Mat p) (x₀ u : St p) (t : F) :
    sl2Step M (ln x₀ u t) = ln (sl2Step M x₀) (sl2Step M u) t := by
  simp only [sl2Step, ln, St.mk.injEq]; refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

/-- **Theorem K, generic lines.**  For every prime p ≡ 3 (mod 4) above 1024 and every key with
`Key.Lin`: no round maps a line into a line when the line's direction after the SL(2) step is
generic.  The XOR steps are not used. -/
theorem round_no_line_generic (hp : 1024 < p) {K : Key p} (hK : K.Lin) {x₀ u w₀ w₁ : St p}
    (hu : GenericDir (sl2Step K.M u)) (h : ∀ t, ∃ s, round K (ln x₀ u t) = ln w₀ w₁ s) :
    False := by
  -- after undoing the rotation, a′ = w₀.a·rd + s·(w₁.a·rd) and c′ = w₀.c + s·w₁.c
  have key : ∀ t, ∃ s, (crossMix K (feistel4 (ln (sl2Step K.M x₀) (sl2Step K.M u) t))).a =
      w₀.a * K.rd + s * (w₁.a * K.rd) ∧
      (crossMix K (feistel4 (ln (sl2Step K.M x₀) (sl2Step K.M u) t))).c = w₀.c + s * w₁.c := by
    intro t
    obtain ⟨s, hs⟩ := h t
    refine ⟨s, ?_⟩
    have e := congrArg (rotStepInv K) hs
    simp only [round, rotStep_left_inv hK.rot, sl2_ln] at e
    rw [e]; simp only [rotStepInv, ln]; refine ⟨by grind, trivial⟩
  by_cases hw : w₁.a * K.rd = 0 ∧ w₁.c = 0
  · -- a′ is constant
    apply line_core_generic hp K hu (ν := 1) (μ := 0) (e := w₀.a * K.rd)
      (fun h0 => Modulus.one_ne_zero (p := p) h0.1)
    intro t
    obtain ⟨s, ha, -⟩ := key t
    rw [ha, hw.1]; grind
  · -- w₁.c·a′ − (w₁.a·rd)·c′ is constant
    apply line_core_generic hp K hu (ν := w₁.c + 143 * -(w₁.a * K.rd)) (μ := -(w₁.a * K.rd))
      (e := w₁.c * (w₀.a * K.rd) - w₁.a * K.rd * w₀.c)
    · intro ⟨h1, h2⟩
      exact hw ⟨by grind, by grind⟩
    · intro t
      obtain ⟨s, ha, hc⟩ := key t
      rw [ha, hc]; grind

/-- **Theorem K for MonsterHash v1.0, generic lines.**  No round of the v1.0 permutation maps a
line into a line when the line's direction after that round's SL(2) step is generic. -/
theorem v10_round_no_line_generic (i : Nat) {x₀ u w₀ w₁ : St P127}
    (hu : GenericDir (sl2Step (V10.key i).M u))
    (h : ∀ t, ∃ s, round (V10.key i) (ln x₀ u t) = ln w₀ w₁ s) : False :=
  round_no_line_generic (by decide) (V10.key_valid i).toLin hu h

end MonsterHash.Shape
