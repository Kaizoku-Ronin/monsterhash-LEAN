/-
Theorems J5 and J6: nothing survives three Feistel steps, and no line or hyperplane survives four.

Three Feistel steps, without the cross-mix, map no line into a line, no plane into a plane and no
hyperplane into a hyperplane, at every prime p ≡ 3 (mod 4) above 64 (Theorem J5).  Four steps map
no line into a line and no hyperplane into a hyperplane, above 256 (Theorem J6).

**The degree argument.**  Along a line x₀ + t·u, with each fold's sign fixed, the halves after
three steps are polynomials in t.  If u's right half ζ is nonzero, L₃ − m has degree 4 and
R₃ − m degree 8, with top coefficients ζ⁴ and ζ⁸ in 𝔽ₚ[i], each up to conjugation.  If ζ = 0 and
u's left half η is not, the degrees are 2 and 4, with tops η² and η⁴.  A functional
λ = (λ_L, λ_R) on the output then has exact degree 8 (or 4) whenever λ_R sees the top and its
conjugate, or exact degree 4 (or 2) whenever λ_R = 0 and λ_L sees the top of L₃ (`Good3`).  The
product over the eight sign patterns has degree at most 64.  If λ were constant along the line
it would vanish on all of 𝔽ₚ, so p ≤ 64 (`three_steps_core`).

* Lines (`three_steps_no_line`).  The functionals that vanish on the target line's direction w
  form a 3-dimensional space.  If w has a left half, the space has a member with right half
  (1, 0) or (0, 1), whichever sees the top.  If not, it contains every (λ_L, 0).
* Hyperplanes (`three_steps_no_hyperplane`).  The source hyperplane h · x = c contains lines whose
  right half (if h's left half is nonzero) or left half (if it is zero) can be chosen freely.
  (1, 0) or (2, 1) makes the target's normal see the top, since Im((2 + i)⁴) = 24 and
  Im((2 + i)⁸) = −336 = −2⁴·3·7.
* Planes (`three_steps_no_plane`).  The cases with a fixed right half, or a target that sees
  only the left half, are in `ShapeThree`.  If the plane's right halves cover 𝔽ₚ², or the
  target's two functionals have independent right halves, the same choices work.  What is left
  is both ranks 1 (`three_steps_rank1`).  The plane has a direction e with no right half, and
  the target a functional μ with no right half.  Along e, μ · F³ = const makes μ · G affine
  along a line of direction e_L, and Theorem J1 leaves two shapes:
  - μ ∝ (1, 0) and e_L ∝ (1, ±1).  The slope condition then makes (e_a, −e_b) · G affine along
    the plane's other direction, which J1 forbids.
  - μ ∝ (0, 1).  Then the plane is {b = 0, d = m}, the plane that survives two steps.  On it the
    target's other functional is not constant: five explicit points force it to vanish.

**Four steps** (`four_steps_no_line`, `four_steps_no_hyperplane`).  The same count one step
further: degrees up to 16, sixteen sign patterns, a product of degree at most 256, and
Im((2 + i)¹⁶) = 2⁵·3·7·17·31.  Planes through four steps are not covered.  Their analogue of
`three_steps_rank1` is not settled by J1, because μ · G then runs along a parabola, not a line.
-/
import MonsterHash.ShapeLineSpecial
import MonsterHash.ShapeThree

namespace MonsterHash.Shape
open MonsterHash MonsterHash.Fold MonsterHash.Round MonsterHash.Poly MonsterHash.PolyAlg

set_option linter.unusedSectionVars false

variable {p : Nat} [NeZero p] [Modulus p]
local notation "F" => Fin p

/-! ## Three forward steps on polynomials -/

/-- Three forward steps from (L, R) = (h₀, h₁) with signs σ₁, σ₂, σ₃: the pair (h₃, h₄). -/
def fwd3 (σ₁ σ₂ σ₃ : F) (h₀ h₁ : List F × List F) : (List F × List F) × (List F × List F) :=
  let h₂ := fwdP σ₁ h₀ h₁
  let h₃ := fwdP σ₂ h₁ h₂
  (h₃, fwdP σ₃ h₂ h₃)

theorem fwd3_eval (h₀ h₁ : List F × List F) (t : F) :
    ∃ σ₁ σ₂ σ₃ : F, (σ₁ = 1 ∨ σ₁ = -1) ∧ (σ₂ = 1 ∨ σ₂ = -1) ∧ (σ₃ = 1 ∨ σ₃ = -1) ∧
      feistelRound (feistelRound (feistelRound
          ⟨peval h₀.1 t, peval h₀.2 t, peval h₁.1 t, peval h₁.2 t⟩)) =
        ⟨peval (fwd3 σ₁ σ₂ σ₃ h₀ h₁).1.1 t, peval (fwd3 σ₁ σ₂ σ₃ h₀ h₁).1.2 t,
          peval (fwd3 σ₁ σ₂ σ₃ h₀ h₁).2.1 t, peval (fwd3 σ₁ σ₂ σ₃ h₀ h₁).2.2 t⟩ := by
  let σ₁ := sig (peval h₁.1 t, peval h₁.2 t)
  let h₂ := fwdP σ₁ h₀ h₁
  let σ₂ := sig (peval h₂.1 t, peval h₂.2 t)
  let h₃ := fwdP σ₂ h₁ h₂
  let σ₃ := sig (peval h₃.1 t, peval h₃.2 t)
  refine ⟨σ₁, σ₂, σ₃, sig_cases _, sig_cases _, sig_cases _, ?_⟩
  rw [fwd_eval h₀ h₁ t, fwd_eval h₁ h₂ t, fwd_eval h₂ h₃ t]
  rfl

/-- **Moving R.**  Along (a₀ + t·ua, b₀ + t·ub, c₀ + t·uc, d₀ + t·ud), after three steps
L₃ − m has degree 4 and R₃ − m degree 8. -/
theorem fwd3_topA (σ₁ σ₂ σ₃ a₀ ua b₀ ub c₀ uc d₀ ud : F) :
    Top (cs (fwd3 σ₁ σ₂ σ₃ ([a₀, ua], [b₀, ub]) ([c₀, uc], [d₀, ud])).1.1) 4
        (sqs σ₂ (sqs σ₁ (uc, ud))).1 ∧
      Top (cs (fwd3 σ₁ σ₂ σ₃ ([a₀, ua], [b₀, ub]) ([c₀, uc], [d₀, ud])).1.2) 4
        (sqs σ₂ (sqs σ₁ (uc, ud))).2 ∧
      Top (cs (fwd3 σ₁ σ₂ σ₃ ([a₀, ua], [b₀, ub]) ([c₀, uc], [d₀, ud])).2.1) 8
        (sqs σ₃ (sqs σ₂ (sqs σ₁ (uc, ud)))).1 ∧
      Top (cs (fwd3 σ₁ σ₂ σ₃ ([a₀, ua], [b₀, ub]) ([c₀, uc], [d₀, ud])).2.2) 8
        (sqs σ₃ (sqs σ₂ (sqs σ₁ (uc, ud)))).2 := by
  let h₀ : List F × List F := ([a₀, ua], [b₀, ub])
  let h₁ : List F × List F := ([c₀, uc], [d₀, ud])
  let h₂ := fwdP σ₁ h₀ h₁
  have t1a : Top (cs h₁.1) 1 (uc, ud).1 := top_cs (Nat.le_refl _) (top_lin c₀ uc)
  have t1b : Top (cs h₁.2) 1 (uc, ud).2 := top_cs (Nat.le_refl _) (top_lin d₀ ud)
  obtain ⟨t2a, t2b⟩ := fwd_top σ₁ (l := h₀) (Nat.le_refl _) t1a t1b (degLe_lin a₀ ua)
    (degLe_lin b₀ ub) (by omega)
  obtain ⟨t3a, t3b⟩ := fwd_top σ₂ (l := h₁) (n := 2 * 1) (by omega) t2a t2b (degLe_lin c₀ uc)
    (degLe_lin d₀ ud) (by omega)
  obtain ⟨t4a, t4b⟩ := fwd_top σ₃ (l := h₂) (n := 2 * (2 * 1)) (by omega) t3a t3b
    (DegLe.of_sub_const t2a.deg) (DegLe.of_sub_const t2b.deg) (by omega)
  exact ⟨t3a, t3b, t4a, t4b⟩

/-- **Fixed R.**  Along (a₀ + t·ua, b₀ + t·ub, c₀, d₀), after three steps L₃ − m has degree 2
and R₃ − m degree 4. -/
theorem fwd3_topB (σ₁ σ₂ σ₃ a₀ ua b₀ ub c₀ d₀ : F) :
    Top (cs (fwd3 σ₁ σ₂ σ₃ ([a₀, ua], [b₀, ub]) ([c₀, 0], [d₀, 0])).1.1) 2
        (sqs σ₂ (ua, ub)).1 ∧
      Top (cs (fwd3 σ₁ σ₂ σ₃ ([a₀, ua], [b₀, ub]) ([c₀, 0], [d₀, 0])).1.2) 2
        (sqs σ₂ (ua, ub)).2 ∧
      Top (cs (fwd3 σ₁ σ₂ σ₃ ([a₀, ua], [b₀, ub]) ([c₀, 0], [d₀, 0])).2.1) 4
        (sqs σ₃ (sqs σ₂ (ua, ub))).1 ∧
      Top (cs (fwd3 σ₁ σ₂ σ₃ ([a₀, ua], [b₀, ub]) ([c₀, 0], [d₀, 0])).2.2) 4
        (sqs σ₃ (sqs σ₂ (ua, ub))).2 := by
  let h₀ : List F × List F := ([a₀, ua], [b₀, ub])
  let h₁ : List F × List F := ([c₀, 0], [d₀, 0])
  let h₂ := fwdP σ₁ h₀ h₁
  obtain ⟨t2a, t2b⟩ := fwd_top_const σ₁ (l := h₀) (r := h₁) (z := (ua, ub)) (top_lin a₀ ua)
    (top_lin b₀ ub) (degLe_lin0 c₀) (degLe_lin0 d₀)
  obtain ⟨t3a, t3b⟩ := fwd_top σ₂ (l := h₁) (n := 1) (Nat.le_refl _) t2a t2b (degLe_lin0 c₀)
    (degLe_lin0 d₀) (by omega)
  obtain ⟨t4a, t4b⟩ := fwd_top σ₃ (l := h₂) (n := 2 * 1) (by omega) t3a t3b
    (DegLe.of_sub_const t2a.deg) (DegLe.of_sub_const t2b.deg) (by omega)
  exact ⟨t3a, t3b, t4a, t4b⟩

/-- A top of q − m in degree n ≥ 1 is a top of q. -/
theorem Top.of_cs3 {q : List F} {n : Nat} {x : F} (hn : 1 ≤ n) (h : Top (cs q) n x) :
    Top q n x := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  exact ⟨DegLe.of_sub_const h.deg, by rw [← coeff_sub_const_succ q (mid p) k]; exact h.top⟩

/-! ## Signs only conjugate the top -/

theorem sqs1_pm {σ₁ : F} (h₁ : σ₁ = 1 ∨ σ₁ = -1) (z : F × F) :
    ∃ s, (s = 1 ∨ s = -1) ∧ sqs σ₁ z = ((sq1n 1 z).1, s * (sq1n 1 z).2) := by
  have e0 : z = (z.1, 1 * z.2) := Prod.ext rfl (by show z.2 = 1 * z.2; grind)
  refine ⟨σ₁ * 1, pm_mul h₁ (Or.inl rfl), ?_⟩
  conv => lhs; rw [e0]
  rw [sqs_pm h₁ (Or.inl rfl)]; rfl

theorem sqs2_pm {σ₁ σ₂ : F} (h₁ : σ₁ = 1 ∨ σ₁ = -1) (h₂ : σ₂ = 1 ∨ σ₂ = -1) (z : F × F) :
    ∃ s, (s = 1 ∨ s = -1) ∧ sqs σ₂ (sqs σ₁ z) = ((sq1n 2 z).1, s * (sq1n 2 z).2) := by
  obtain ⟨s, hs, e⟩ := sqs1_pm h₁ z
  refine ⟨σ₂ * s, pm_mul h₂ hs, ?_⟩
  rw [e, sqs_pm h₂ hs]; rfl

theorem sqs3_pm {σ₁ σ₂ σ₃ : F} (h₁ : σ₁ = 1 ∨ σ₁ = -1) (h₂ : σ₂ = 1 ∨ σ₂ = -1)
    (h₃ : σ₃ = 1 ∨ σ₃ = -1) (z : F × F) :
    ∃ s, (s = 1 ∨ s = -1) ∧ sqs σ₃ (sqs σ₂ (sqs σ₁ z)) = ((sq1n 3 z).1, s * (sq1n 3 z).2) := by
  obtain ⟨s, hs, e⟩ := sqs2_pm h₁ h₂ z
  refine ⟨σ₃ * s, pm_mul h₃ hs, ?_⟩
  rw [e, sqs_pm h₃ hs]; rfl

/-- The functional l on 𝔽ₚ² sees W and its conjugate: l · W ≠ 0 and l · W̄ ≠ 0. -/
def Sees (l W : F × F) : Prop := l.1 * W.1 + l.2 * W.2 ≠ 0 ∧ l.1 * W.1 - l.2 * W.2 ≠ 0

theorem Sees.pm {l W : F × F} (h : Sees l W) {s : F} (hs : s = 1 ∨ s = -1) :
    l.1 * W.1 + l.2 * (s * W.2) ≠ 0 := by
  rcases hs with rfl | rfl
  · intro h0; exact h.1 (by grind)
  · intro h0; exact h.2 (by grind)

/-- The direction u and the functional l for which l · F³ has a nonzero top along x₀ + t·u,
whatever the signs. -/
def Good3 (u l : St p) : Prop :=
  Sees (l.c, l.d) (sq1n 3 (u.c, u.d)) ∨
    (l.c = 0 ∧ l.d = 0 ∧ Sees (l.a, l.b) (sq1n 2 (u.c, u.d))) ∨
    (u.c = 0 ∧ u.d = 0 ∧ Sees (l.c, l.d) (sq1n 2 (u.a, u.b))) ∨
    (u.c = 0 ∧ u.d = 0 ∧ l.c = 0 ∧ l.d = 0 ∧ Sees (l.a, l.b) (sq1n 1 (u.a, u.b)))

/-! ## The top of a functional of the output -/

theorem lin4_top_R {P₁ P₂ P₃ P₄ : List F} {m n : Nat} {x₃ x₄ : F} (h₁ : DegLe P₁ m)
    (h₂ : DegLe P₂ m) (h₃ : Top P₃ n x₃) (h₄ : Top P₄ n x₄) (hmn : m < n) (η₁ η₂ η₃ η₄ e : F) :
    Top (lin4 η₁ η₂ η₃ η₄ e P₁ P₂ P₃ P₄) n (η₃ * x₃ + η₄ * x₄) := by
  unfold lin4
  have L : DegLe (padd (pscale η₁ P₁) (pscale η₂ P₂)) m := (h₁.scale η₁).add (h₂.scale η₂)
  have A : Top (padd (padd (pscale η₁ P₁) (pscale η₂ P₂)) (pscale η₃ P₃)) n (η₃ * x₃) :=
    top_low_add L (top_pscale η₃ h₃) hmn
  have B : Top (padd (pscale η₄ P₄) (pC (-e))) n (η₄ * x₄) :=
    top_add_low (top_pscale η₄ h₄) (degLe_pC _) (by omega)
  exact top_add A B

theorem lin4_top_L {P₁ P₂ P₃ P₄ : List F} {n : Nat} {x₁ x₂ : F} (h₁ : Top P₁ n x₁)
    (h₂ : Top P₂ n x₂) (hn : 1 ≤ n) (η₁ η₂ e : F) :
    Top (lin4 η₁ η₂ 0 0 e P₁ P₂ P₃ P₄) n (η₁ * x₁ + η₂ * x₂) := by
  unfold lin4
  have A : Top (padd (pscale η₁ P₁) (pscale η₂ P₂)) n (η₁ * x₁ + η₂ * x₂) :=
    top_add (top_pscale η₁ h₁) (top_pscale η₂ h₂)
  have B : Top (padd (padd (pscale η₁ P₁) (pscale η₂ P₂)) (pscale 0 P₃)) n
      (η₁ * x₁ + η₂ * x₂) := top_add_low A (degLe_scale_zero P₃) (by omega)
  exact top_add_low B ((degLe_scale_zero P₄).add (degLe_pC _)) (by omega)

/-- l · F³ − e along the line x₀ + t·u, with the three signs fixed. -/
def q3 (l : St p) (e : F) (x₀ u : St p) (σ₁ σ₂ σ₃ : F) : List F :=
  lin4 l.a l.b l.c l.d e (fwd3 σ₁ σ₂ σ₃ (lh0 x₀ u) (lh1 x₀ u)).1.1
    (fwd3 σ₁ σ₂ σ₃ (lh0 x₀ u) (lh1 x₀ u)).1.2 (fwd3 σ₁ σ₂ σ₃ (lh0 x₀ u) (lh1 x₀ u)).2.1
    (fwd3 σ₁ σ₂ σ₃ (lh0 x₀ u) (lh1 x₀ u)).2.2

/-- For every sign pattern, l · F³ − e has exact degree 8, 4 or 2 along the line. -/
theorem q3_exact {u l : St p} (hG : Good3 u l) (e : F) (x₀ : St p) {σ₁ σ₂ σ₃ : F}
    (h₁ : σ₁ = 1 ∨ σ₁ = -1) (h₂ : σ₂ = 1 ∨ σ₂ = -1) (h₃ : σ₃ = 1 ∨ σ₃ = -1) :
    ∃ d, d ≤ 8 ∧ Exact (q3 l e x₀ u σ₁ σ₂ σ₃) d := by
  rcases hG with hS | ⟨hlc, hld, hS⟩ | ⟨huc, hud, hS⟩ | ⟨huc, hud, hlc, hld, hS⟩
  · -- R moves and l's right half sees ζ⁸
    obtain ⟨t3a, t3b, t4a, t4b⟩ := fwd3_topA σ₁ σ₂ σ₃ x₀.a u.a x₀.b u.b x₀.c u.c x₀.d u.d
    obtain ⟨s, hs, hW⟩ := sqs3_pm h₁ h₂ h₃ (u.c, u.d)
    rw [hW] at t4a t4b
    have T := lin4_top_R (DegLe.of_sub_const t3a.deg) (DegLe.of_sub_const t3b.deg)
      (t4a.of_cs3 (by omega)) (t4b.of_cs3 (by omega)) (by omega) l.a l.b l.c l.d e
    exact ⟨8, Nat.le_refl _, T.exact (hS.pm hs)⟩
  · -- R moves, l has no right half and its left half sees ζ⁴
    obtain ⟨t3a, t3b, -, -⟩ := fwd3_topA σ₁ σ₂ σ₃ x₀.a u.a x₀.b u.b x₀.c u.c x₀.d u.d
    obtain ⟨s, hs, hW⟩ := sqs2_pm h₁ h₂ (u.c, u.d)
    rw [hW] at t3a t3b
    have T := lin4_top_L (P₃ := (fwd3 σ₁ σ₂ σ₃ (lh0 x₀ u) (lh1 x₀ u)).2.1)
      (P₄ := (fwd3 σ₁ σ₂ σ₃ (lh0 x₀ u) (lh1 x₀ u)).2.2)
      (t3a.of_cs3 (by omega)) (t3b.of_cs3 (by omega)) (by omega) l.a l.b e
    refine ⟨4, by omega, ?_⟩
    unfold q3
    rw [hlc, hld]
    exact T.exact (hS.pm hs)
  · -- R fixed and l's right half sees η⁴
    have e1 : lh1 x₀ u = ([x₀.c, 0], [x₀.d, 0]) := by simp only [lh1, huc, hud]
    obtain ⟨t3a, t3b, t4a, t4b⟩ := fwd3_topB σ₁ σ₂ σ₃ x₀.a u.a x₀.b u.b x₀.c x₀.d
    obtain ⟨s, hs, hW⟩ := sqs2_pm h₂ h₃ (u.a, u.b)
    rw [hW] at t4a t4b
    have T := lin4_top_R (DegLe.of_sub_const t3a.deg) (DegLe.of_sub_const t3b.deg)
      (t4a.of_cs3 (by omega)) (t4b.of_cs3 (by omega)) (by omega) l.a l.b l.c l.d e
    refine ⟨4, by omega, ?_⟩
    unfold q3
    rw [e1]
    exact T.exact (hS.pm hs)
  · -- R fixed, l has no right half and its left half sees η²
    have e1 : lh1 x₀ u = ([x₀.c, 0], [x₀.d, 0]) := by simp only [lh1, huc, hud]
    obtain ⟨t3a, t3b, -, -⟩ := fwd3_topB σ₁ σ₂ σ₃ x₀.a u.a x₀.b u.b x₀.c x₀.d
    obtain ⟨s, hs, hW⟩ := sqs1_pm h₂ (u.a, u.b)
    rw [hW] at t3a t3b
    have T := lin4_top_L
      (P₃ := (fwd3 σ₁ σ₂ σ₃ (lh0 x₀ u) ([x₀.c, 0], [x₀.d, 0])).2.1)
      (P₄ := (fwd3 σ₁ σ₂ σ₃ (lh0 x₀ u) ([x₀.c, 0], [x₀.d, 0])).2.2)
      (t3a.of_cs3 (by omega)) (t3b.of_cs3 (by omega)) (by omega) l.a l.b e
    refine ⟨2, by omega, ?_⟩
    unfold q3
    rw [e1, hlc, hld]
    exact T.exact (hS.pm hs)

/-- **The three-step degree argument.**  If l sees the top along the line x₀ + t·u, then l · F³
is not constant along it, for p > 64. -/
theorem three_steps_core (hp : 64 < p) {x₀ u l : St p} {e : F} (hG : Good3 u l)
    (H : ∀ t, dot l (feistelRound (feistelRound (feistelRound (ln x₀ u t)))) = e) : False := by
  obtain ⟨d, hd, hE⟩ := Exact.both
    (f := fun σ₁ => both fun σ₂ => both fun σ₃ => q3 l e x₀ u σ₁ σ₂ σ₃)
    (fun σ₁ h₁ => Exact.both (f := fun σ₂ => both fun σ₃ => q3 l e x₀ u σ₁ σ₂ σ₃)
      (fun σ₂ h₂ => Exact.both (f := fun σ₃ => q3 l e x₀ u σ₁ σ₂ σ₃)
        (fun σ₃ h₃ => q3_exact hG e x₀ h₁ h₂ h₃)))
  have hz : ∀ t, peval (both fun σ₁ => both fun σ₂ => both fun σ₃ => q3 l e x₀ u σ₁ σ₂ σ₃) t
      = 0 := by
    intro t
    obtain ⟨σ₁, σ₂, σ₃, h₁, h₂, h₃, hF⟩ := fwd3_eval (lh0 x₀ u) (lh1 x₀ u) t
    have k := H t
    rw [ln_eval, hF] at k
    refine peval_both_zero (f := fun σ₁ => both fun σ₂ => both fun σ₃ => q3 l e x₀ u σ₁ σ₂ σ₃)
      h₁ ?_
    refine peval_both_zero (f := fun σ₂ => both fun σ₃ => q3 l e x₀ u σ₁ σ₂ σ₃) h₂ ?_
    refine peval_both_zero (f := fun σ₃ => q3 l e x₀ u σ₁ σ₂ σ₃) h₃ ?_
    show peval (q3 l e x₀ u σ₁ σ₂ σ₃) t = 0
    unfold q3
    rw [peval_lin4]
    generalize fwd3 σ₁ σ₂ σ₃ (lh0 x₀ u) (lh1 x₀ u) = W at k ⊢
    unfold dot at k
    dsimp only at k
    grind
  have := hE.p_le hz
  omega

/-! ## Choosing what sees the top -/

theorem sq1_ne {z : F × F} (hz : ¬(z.1 = 0 ∧ z.2 = 0)) : ¬((sq1 z).1 = 0 ∧ (sq1 z).2 = 0) := by
  rintro ⟨h1, h2⟩
  simp only [sq1, sqs] at h1 h2
  by_cases ha : z.1 = 0
  · by_cases hb : z.2 = 0
    · exact hz ⟨ha, hb⟩
    · rw [ha] at h1; exact mulNZ hb hb (by grind)
  · by_cases hb : z.2 = 0
    · rw [hb] at h1; exact mulNZ ha ha (by grind)
    · exact mulNZ (mulNZ (mulNZ two_ne one_ne) ha) hb h2

/-- A nonzero z stays nonzero under squaring in 𝔽ₚ[i]. -/
theorem sq1n_ne (k : Nat) {z : F × F} (hz : ¬(z.1 = 0 ∧ z.2 = 0)) :
    ¬((sq1n k z).1 = 0 ∧ (sq1n k z).2 = 0) := by
  induction k with
  | zero => exact hz
  | succ k ih => exact sq1_ne ih

/-- A nonzero W is seen by (1, 0) or by (0, 1). -/
theorem sees_axis {W : F × F} (hW : ¬(W.1 = 0 ∧ W.2 = 0)) : ∃ l : F × F, Sees l W := by
  by_cases h1 : W.1 = 0
  · have h2 : W.2 ≠ 0 := fun h => hW ⟨h1, h⟩
    exact ⟨(0, 1), fun h0 => h2 (by dsimp only at h0; grind),
      fun h0 => h2 (by dsimp only at h0; grind)⟩
  · exact ⟨(1, 0), fun h0 => h1 (by dsimp only at h0; grind),
      fun h0 => h1 (by dsimp only at h0; grind)⟩

theorem sq1n_one_zero (k : Nat) : sq1n k ((1 : F), (0 : F)) = (1, 0) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show sq1 (sq1n k (1, 0)) = (1, 0)
    rw [ih]
    simp only [sq1, sqs, Prod.mk.injEq]
    constructor <;> grind

/-- A real top: l sees (1, 0)^(2^k) = (1, 0) when l₁ ≠ 0. -/
theorem sees_10 {l : F × F} (h1 : l.1 ≠ 0) (k : Nat) : Sees l (sq1n k ((1 : F), (0 : F))) := by
  rw [sq1n_one_zero]
  exact ⟨fun h0 => h1 (by dsimp only at h0; grind), fun h0 => h1 (by dsimp only at h0; grind)⟩

/-- An imaginary top: l = (0, l₂) sees any W with W₂ ≠ 0. -/
theorem sees_im {l W : F × F} (h1 : l.1 = 0) (h2 : l.2 ≠ 0) (hW2 : W.2 ≠ 0) : Sees l W := by
  refine ⟨fun h0 => mulNZ h2 hW2 ?_, fun h0 => mulNZ h2 hW2 ?_⟩ <;> rw [h1] at h0 <;> grind

/-- Im((1 + i)²) = 2. -/
theorem im_sq1_11 : (sq1n 1 ((1 : F), (1 : F))).2 ≠ 0 := by
  have e : (sq1n 1 ((1 : F), (1 : F))).2 = 2 := by simp only [sq1n, sq1, sqs]; grind
  rw [e]; exact two_ne

/-- Im((2 + i)⁴) = 24. -/
theorem im_sq2_21 : (sq1n 2 ((2 : F), (1 : F))).2 ≠ 0 := by
  have e : (sq1n 2 ((2 : F), (1 : F))).2 = 2 * (2 * (2 * 3)) := by
    simp only [sq1n, sq1, sqs]; grind
  rw [e]; exact mulNZ two_ne (mulNZ two_ne (mulNZ two_ne three_ne))

theorem seven_ne_of (hp : 7 < p) : (7 : F) ≠ 0 := by
  intro h
  have h7 := congrArg Fin.val h
  have : (7 : Fin p).val = 7 := by show (Fin.ofNat p 7).val = 7; exact val_ofNat_lt hp
  rw [this] at h7
  simp at h7

/-- Im((2 + i)⁸) = −336 = −2⁴·3·7. -/
theorem im_sq3_21 (hp : 7 < p) : (sq1n 3 ((2 : F), (1 : F))).2 ≠ 0 := by
  have e : (sq1n 3 ((2 : F), (1 : F))).2 = -(2 * (2 * (2 * (2 * (3 * 7))))) := by
    simp only [sq1n, sq1, sqs]; grind
  rw [e]
  intro h
  exact mulNZ two_ne (mulNZ two_ne (mulNZ two_ne (mulNZ two_ne (mulNZ three_ne
    (seven_ne_of hp))))) (by grind)

/-! ## Lines -/

/-- **Theorem J5 (lines).**  Three Feistel steps map no line into a line, for p > 64. -/
theorem three_steps_no_line (hp : 64 < p) {r u s w : St p} (hu : NZ u)
    (H : ∀ t, ∃ τ, feistelRound (feistelRound (feistelRound (ln r u t))) = ln s w τ) :
    False := by
  -- a functional that vanishes on w and sees the top along the line
  obtain ⟨l, hlw, hG⟩ : ∃ l : St p, dot l w = 0 ∧ Good3 u l := by
    by_cases hR : u.c = 0 ∧ u.d = 0
    · have hL : ¬((u.a, u.b).1 = 0 ∧ (u.a, u.b).2 = 0) := fun hL =>
        hu ⟨hL.1, hL.2, hR.1, hR.2⟩
      by_cases hwL : w.a = 0 ∧ w.b = 0
      · obtain ⟨k, hk⟩ := sees_axis (sq1n_ne 1 hL)
        exact ⟨⟨k.1, k.2, 0, 0⟩, by unfold dot; dsimp only; rw [hwL.1, hwL.2]; grind,
          Or.inr (Or.inr (Or.inr ⟨hR.1, hR.2, rfl, rfl, hk⟩))⟩
      · obtain ⟨k, hk⟩ := sees_axis (sq1n_ne 2 hL)
        obtain ⟨x, y, hxy⟩ := solve2 hwL (-(k.1 * w.c + k.2 * w.d))
        exact ⟨⟨x, y, k.1, k.2⟩, by unfold dot; dsimp only; grind,
          Or.inr (Or.inr (Or.inl ⟨hR.1, hR.2, hk⟩))⟩
    · have hR' : ¬((u.c, u.d).1 = 0 ∧ (u.c, u.d).2 = 0) := hR
      by_cases hwL : w.a = 0 ∧ w.b = 0
      · obtain ⟨k, hk⟩ := sees_axis (sq1n_ne 2 hR')
        exact ⟨⟨k.1, k.2, 0, 0⟩, by unfold dot; dsimp only; rw [hwL.1, hwL.2]; grind,
          Or.inr (Or.inl ⟨rfl, rfl, hk⟩)⟩
      · obtain ⟨k, hk⟩ := sees_axis (sq1n_ne 3 hR')
        obtain ⟨x, y, hxy⟩ := solve2 hwL (-(k.1 * w.c + k.2 * w.d))
        exact ⟨⟨x, y, k.1, k.2⟩, by unfold dot; dsimp only; grind, Or.inl hk⟩
  refine three_steps_core hp (x₀ := r) (u := u) (l := l) (e := dot l s) hG (fun t => ?_)
  obtain ⟨τ, hτ⟩ := H t
  rw [hτ]
  unfold dot ln at *
  dsimp only at *
  grind

/-! ## Hyperplanes -/

theorem exists_dot {h : St p} (hh : NZ h) (c : F) : ∃ x : St p, dot h x = c := by
  by_cases ha : h.a = 0
  · by_cases hb : h.b = 0
    · by_cases hc : h.c = 0
      · have hd : h.d ≠ 0 := fun hd => hh ⟨ha, hb, hc, hd⟩
        obtain ⟨t, ht⟩ := solve hd c
        exact ⟨⟨0, 0, 0, t⟩, by unfold dot; dsimp only; grind⟩
      · obtain ⟨t, ht⟩ := solve hc c
        exact ⟨⟨0, 0, t, 0⟩, by unfold dot; dsimp only; grind⟩
    · obtain ⟨t, ht⟩ := solve hb c
      exact ⟨⟨0, t, 0, 0⟩, by unfold dot; dsimp only; grind⟩
  · obtain ⟨t, ht⟩ := solve ha c
    exact ⟨⟨t, 0, 0, 0⟩, by unfold dot; dsimp only; grind⟩

/-- **Theorem J5 (hyperplanes).**  Three Feistel steps map no hyperplane into a hyperplane, for
p > 64. -/
theorem three_steps_no_hyperplane (hp : 64 < p) {h η : St p} {c e : F} (hh : NZ h) (hη : NZ η)
    (H : ∀ x, dot h x = c → dot η (feistelRound (feistelRound (feistelRound x))) = e) :
    False := by
  obtain ⟨x₀, hx₀⟩ := exists_dot hh c
  -- a direction in the hyperplane along which η sees the top
  obtain ⟨u, hu, hG⟩ : ∃ u : St p, dot h u = 0 ∧ Good3 u η := by
    by_cases hL : h.a = 0 ∧ h.b = 0
    · -- the direction's left half is free
      have hu0 : ∀ y₁ y₂ : F, dot h ⟨y₁, y₂, 0, 0⟩ = 0 := fun y₁ y₂ => by
        unfold dot; dsimp only; rw [hL.1, hL.2]; grind
      by_cases hR : η.c = 0 ∧ η.d = 0
      · by_cases ha : η.a = 0
        · have hb : η.b ≠ 0 := fun hb => hη ⟨ha, hb, hR.1, hR.2⟩
          exact ⟨⟨1, 1, 0, 0⟩, hu0 1 1,
            Or.inr (Or.inr (Or.inr ⟨rfl, rfl, hR.1, hR.2, sees_im ha hb im_sq1_11⟩))⟩
        · exact ⟨⟨1, 0, 0, 0⟩, hu0 1 0,
            Or.inr (Or.inr (Or.inr ⟨rfl, rfl, hR.1, hR.2, sees_10 ha 1⟩))⟩
      · by_cases hc : η.c = 0
        · have hd : η.d ≠ 0 := fun hd => hR ⟨hc, hd⟩
          exact ⟨⟨2, 1, 0, 0⟩, hu0 2 1, Or.inr (Or.inr (Or.inl ⟨rfl, rfl,
            sees_im hc hd im_sq2_21⟩))⟩
        · exact ⟨⟨1, 0, 0, 0⟩, hu0 1 0, Or.inr (Or.inr (Or.inl ⟨rfl, rfl, sees_10 hc 2⟩))⟩
    · -- the direction's right half is free
      have hu0 : ∀ z₁ z₂ : F, ∃ x y : F, dot h ⟨x, y, z₁, z₂⟩ = 0 := fun z₁ z₂ => by
        obtain ⟨x, y, hxy⟩ := solve2 hL (-(h.c * z₁ + h.d * z₂))
        exact ⟨x, y, by unfold dot; dsimp only; grind⟩
      by_cases hR : η.c = 0 ∧ η.d = 0
      · by_cases ha : η.a = 0
        · have hb : η.b ≠ 0 := fun hb => hη ⟨ha, hb, hR.1, hR.2⟩
          obtain ⟨x, y, hxy⟩ := hu0 2 1
          exact ⟨⟨x, y, 2, 1⟩, hxy, Or.inr (Or.inl ⟨hR.1, hR.2, sees_im ha hb im_sq2_21⟩)⟩
        · obtain ⟨x, y, hxy⟩ := hu0 1 0
          exact ⟨⟨x, y, 1, 0⟩, hxy, Or.inr (Or.inl ⟨hR.1, hR.2, sees_10 ha 2⟩)⟩
      · by_cases hc : η.c = 0
        · have hd : η.d ≠ 0 := fun hd => hR ⟨hc, hd⟩
          obtain ⟨x, y, hxy⟩ := hu0 2 1
          exact ⟨⟨x, y, 2, 1⟩, hxy, Or.inl (sees_im hc hd (im_sq3_21 (by omega)))⟩
        · obtain ⟨x, y, hxy⟩ := hu0 1 0
          exact ⟨⟨x, y, 1, 0⟩, hxy, Or.inl (sees_10 hc 3)⟩
  refine three_steps_core hp (x₀ := x₀) (u := u) (l := η) (e := e) hG (fun t => H _ ?_)
  unfold dot ln at *
  dsimp only at *
  grind

/-! ## Planes: both ranks 1 -/

/-- After one step along r + κ·w, the new right half L + K(R), first coordinate. -/
def rb1 (r w : St p) (κ : F) : F := r.a + κ * w.a + (bsFold (r.c + κ * w.c) (r.d + κ * w.d)).1

/-- The second coordinate. -/
def rb2 (r w : St p) (κ : F) : F := r.b + κ * w.b + (bsFold (r.c + κ * w.c) (r.d + κ * w.d)).2

/-- If e has no right half, one step maps r + κ·w + τ·e to (R(κ), B(κ) + τ·e_L). -/
theorem fr_pl_e {r w e : St p} (heR : e.c = 0 ∧ e.d = 0) (κ τ : F) :
    feistelRound (pl r w e κ τ) =
      ⟨r.c + κ * w.c, r.d + κ * w.d, rb1 r w κ + τ * e.a, rb2 r w κ + τ * e.b⟩ := by
  have e1 : r.c + κ * w.c + τ * e.c = r.c + κ * w.c := by rw [heR.1]; grind
  have e2 : r.d + κ * w.d + τ * e.d = r.d + κ * w.d := by rw [heR.2]; grind
  simp only [pl, feistelRound, rb1, rb2, St.mk.injEq]
  rw [e1, e2]
  refine ⟨rfl, rfl, by grind, by grind⟩

theorem dot_fr_left {μ : St p} (hμ : μ.c = 0 ∧ μ.d = 0) (y : St p) :
    dot μ (feistelRound y) = μ.a * y.c + μ.b * y.d := by
  simp only [dot, feistelRound]; rw [hμ.1, hμ.2]; grind

/-- μ · F³ on the plane, for μ with no right half, through μ · G after two steps. -/
theorem rank1_gμ {r w e μ : St p} {c₁ : F} (heR : e.c = 0 ∧ e.d = 0) (hμR : μ.c = 0 ∧ μ.d = 0)
    (H : ∀ κ τ, dot μ (feistelRound (feistelRound (feistelRound (pl r w e κ τ)))) = c₁)
    (κ τ : F) :
    gμ μ.a μ.b (rb1 r w κ + τ * e.a) (rb2 r w κ + τ * e.b) =
      c₁ - μ.a * (r.c + κ * w.c + rb1 r w κ) - μ.b * (r.d + κ * w.d + rb2 r w κ) -
        τ * (μ.a * e.a + μ.b * e.b) := by
  have k := H κ τ
  rw [fr_pl_e heR, dot_fr_left hμR] at k
  simp only [feistelRound] at k
  unfold gμ
  grind

theorem sgn_zero3 : sgn (0 : F) = -1 := by
  apply sgn_of_lt
  have h0 : (0 : F).val = 0 := by show (Fin.ofNat p 0).val = 0; exact val_ofNat_lt (by
    have := seven_le (p := p); omega)
  rw [h0]; have := seven_le (p := p); omega

theorem sgn_one3 : sgn (1 : F) = -1 := by
  apply sgn_of_lt
  rw [one_val]; have := seven_le (p := p); omega

theorem sgn_two3 : sgn (2 : F) = -1 := by
  apply sgn_of_lt
  have h2 : (2 : F).val = 2 := by show (Fin.ofNat p 2).val = 2; exact val_ofNat_lt (by
    have := seven_le (p := p); omega)
  rw [h2]; have := seven_le (p := p); omega

theorem sgn_mid3 : sgn (mid p) = 1 := by
  apply sgn_of_le; rw [mid_val]; exact Nat.le_refl _

theorem sgn_neg_one3 : sgn (-1 : F) = 1 := by
  rw [neg_one_eq]; apply sgn_of_le
  rw [val_ofNat_lt (by have := seven_le (p := p); omega)]; have := seven_le (p := p); omega

/-- Three steps from the point (m − c − (c − m)², 0, c, m) of {b = 0, d = m}: one step gives
(c, m, m, m), two give (m, m, c + m, 2m). -/
theorem bd_three_steps (c : F) :
    feistelRound (feistelRound (feistelRound
        (⟨mid p - c - (c - mid p) * (c - mid p), 0, c, mid p⟩ : St p))) =
      ⟨c + mid p, mid p + mid p, mid p + (c * c - mid p * mid p + (c + mid p)),
        mid p + (2 * (sgn (c + mid p) * sgn (mid p + mid p)) * c * mid p + (mid p + mid p))⟩ := by
  have s1 : feistelRound (⟨mid p - c - (c - mid p) * (c - mid p), 0, c, mid p⟩ : St p) =
      ⟨c, mid p, mid p, mid p⟩ := by
    simp only [feistelRound, St.mk.injEq]
    refine ⟨trivial, trivial, ?_, ?_⟩
    · rw [bsFold_fst, ctr_mid, ctr_def]; grind
    · rw [fold_snd_mid]; grind
  have s2 : feistelRound (⟨c, mid p, mid p, mid p⟩ : St p) =
      ⟨mid p, mid p, c + mid p, mid p + mid p⟩ := by
    simp only [feistelRound, St.mk.injEq]
    refine ⟨trivial, trivial, ?_, ?_⟩
    · rw [bsFold_fst, ctr_mid]; grind
    · rw [fold_snd_mid]
  have s3 : feistelRound (⟨mid p, mid p, c + mid p, mid p + mid p⟩ : St p) =
      ⟨c + mid p, mid p + mid p, mid p + (c * c - mid p * mid p + (c + mid p)),
        mid p + (2 * (sgn (c + mid p) * sgn (mid p + mid p)) * c * mid p + (mid p + mid p))⟩ := by
    simp only [feistelRound, St.mk.injEq]
    refine ⟨trivial, trivial, ?_, ?_⟩
    · rw [bsFold_fst, ctr_def, ctr_def]; grind
    · rw [bsFold_snd, ctr_def, ctr_def]; grind
  rw [s1, s2, s3]

/-- **The plane that survives two steps does not survive three.**  On {b = 0, d = m}, no
functional with a right half is constant after three steps. -/
theorem bd_plane_three {l : St p} {c₂ : F} (hlR : ¬(l.c = 0 ∧ l.d = 0))
    (H : ∀ a c, dot l (feistelRound (feistelRound (feistelRound ⟨a, 0, c, mid p⟩))) = c₂) :
    False := by
  have hm2 : mid p + mid p = -1 := by have := two_mid (p := p); grind
  have s2m : sgn (mid p + mid p) = 1 := by rw [hm2]; exact sgn_neg_one3
  have E : ∀ c, l.a * (c + mid p) + l.b * (mid p + mid p) +
      l.c * (mid p + (c * c - mid p * mid p + (c + mid p))) +
      l.d * (mid p + (2 * (sgn (c + mid p) * 1) * c * mid p + (mid p + mid p))) = c₂ := by
    intro c
    have k := H (mid p - c - (c - mid p) * (c - mid p)) c
    rw [bd_three_steps, s2m] at k
    unfold dot at k
    dsimp only at k
    exact k
  -- three points with sgn = −1 (Z = 0, 1, 2) and two with sgn = 1 (Z = m, m + 1)
  have k0 := E (-mid p)
  have k1 := E (1 - mid p)
  have k2 := E (2 - mid p)
  have u0 := E 0
  have u1 := E 1
  rw [show -mid p + mid p = (0 : F) by grind, sgn_zero3] at k0
  rw [show 1 - mid p + mid p = (1 : F) by grind, sgn_one3] at k1
  rw [show 2 - mid p + mid p = (2 : F) by grind, sgn_two3] at k2
  rw [show (0 : F) + mid p = mid p by grind, sgn_mid3] at u0
  rw [show (1 : F) + mid p = mid p + 1 by grind, sgn_mid_add_one] at u1
  have hc : l.c = 0 := cancelL two_ne (by grind)
  have hd : l.d = 0 := cancelL two_ne (by grind)
  exact hlR ⟨hc, hd⟩

/-- **Both ranks 1.**  A plane r + κ·w + τ·e whose direction e has no right half, and a target
with a functional μ that has no right half and a functional l that has one: three steps do not
map the plane into the target. -/
theorem three_steps_rank1 {r w e μ l : St p} {c₁ c₂ : F}
    (heR : e.c = 0 ∧ e.d = 0) (heL : ¬(e.a = 0 ∧ e.b = 0)) (hwR : ¬(w.c = 0 ∧ w.d = 0))
    (hμR : μ.c = 0 ∧ μ.d = 0) (hμL : ¬(μ.a = 0 ∧ μ.b = 0)) (hlR : ¬(l.c = 0 ∧ l.d = 0))
    (H : ∀ κ τ, dot μ (feistelRound (feistelRound (feistelRound (pl r w e κ τ)))) = c₁ ∧
      dot l (feistelRound (feistelRound (feistelRound (pl r w e κ τ)))) = c₂) : False := by
  have G := rank1_gμ heR hμR (fun κ τ => (H κ τ).1)
  -- Theorem J1 along e, at every κ
  have J : ∀ κ, (μ.b = 0 ∧ e.a * e.a = e.b * e.b) ∨ (μ.a = 0 ∧
      ((e.a = 0 ∧ rb1 r w κ = mid p) ∨ (e.b = 0 ∧ rb2 r w κ = mid p))) := fun κ =>
    affine_iff_of hμL heL ⟨c₁ - μ.a * (r.c + κ * w.c + rb1 r w κ) -
        μ.b * (r.d + κ * w.d + rb2 r w κ), -(μ.a * e.a + μ.b * e.b), fun τ => by
      show gμ μ.a μ.b (rb1 r w κ + τ * e.a) (rb2 r w κ + τ * e.b) = _
      rw [G κ τ]; grind⟩
  by_cases hμb : μ.b = 0
  · -- μ ∝ (1, 0), so e_L ∝ (1, ±1)
    have hμa : μ.a ≠ 0 := fun h => hμL ⟨h, hμb⟩
    have hsq : e.a * e.a = e.b * e.b := by
      rcases J 0 with ⟨-, h⟩ | ⟨h, -⟩
      · exact h
      · exact absurd h hμa
    -- along e the slope vanishes: 2 e_a (B₁ − m) − 2 e_b (B₂ − m) + e_a = 0
    have slope : ∀ κ, 2 * e.a * ctr (rb1 r w κ) - 2 * e.b * ctr (rb2 r w κ) + e.a = 0 := by
      intro κ
      have k0 := G κ 0
      have k1 := G κ 1
      rw [hμb, gμ_eq, ctr_add, ctr_add] at k0 k1
      apply cancelL hμa
      grind
    -- so (2e_a, −2e_b) · G is affine along w, which J1 forbids
    have hν : ¬(2 * e.a = 0 ∧ -(2 * e.b) = 0) := fun h =>
      heL ⟨cancelL two_ne h.1, cancelL two_ne (by grind)⟩
    rcases affine_iff_of (x₀ := r.c) (y₀ := r.d) (a := w.c) (b := w.d) hν hwR
        ⟨-(2 * e.a * (r.a + r.c - mid p) - 2 * e.b * (r.b + r.d - mid p) + e.a),
          -(2 * e.a * (w.a + w.c) - 2 * e.b * (w.b + w.d)), fun κ => by
          show gμ (2 * e.a) (-(2 * e.b)) (r.c + κ * w.c) (r.d + κ * w.d) = _
          have s := slope κ
          simp only [rb1, rb2, ctr_def] at s
          unfold gμ
          grind⟩ with ⟨h, -⟩ | ⟨h, -⟩
    · have hb : e.b = 0 := cancelL two_ne (by grind)
      have ha : e.a * e.a = 0 := by rw [hsq, hb]; grind
      by_cases ha' : e.a = 0
      · exact heL ⟨ha', hb⟩
      · exact mulNZ ha' ha' ha
    · have ha : e.a = 0 := cancelL two_ne h
      have hb : e.b * e.b = 0 := by rw [← hsq, ha]; grind
      by_cases hb' : e.b = 0
      · exact heL ⟨ha, hb'⟩
      · exact mulNZ hb' hb' hb
  · -- μ ∝ (0, 1)
    have hμa : μ.a = 0 := by
      rcases J 0 with ⟨h, -⟩ | ⟨h, -⟩
      · exact absurd h hμb
      · exact h
    have J' : ∀ κ, (e.a = 0 ∧ rb1 r w κ = mid p) ∨ (e.b = 0 ∧ rb2 r w κ = mid p) := fun κ => by
      rcases J κ with ⟨h, -⟩ | ⟨-, h⟩
      · exact absurd h hμb
      · exact h
    by_cases hea : e.a = 0
    · -- e_L ∝ (0, 1): the line B(0) + τ·e_L is the axis B₁ = m, where μ · G = 0
      have heb : e.b ≠ 0 := fun h => heL ⟨hea, h⟩
      have hB1 : rb1 r w 0 = mid p := by
        rcases J' 0 with ⟨-, h⟩ | ⟨h, -⟩
        · exact h
        · exact absurd h heb
      have k0 := G 0 0
      have k1 := G 0 1
      rw [hμa, hea] at k0 k1
      have x0 : rb1 r w 0 + 0 * 0 = mid p := by rw [hB1]; grind
      have x1 : rb1 r w 0 + 1 * 0 = mid p := by rw [hB1]; grind
      rw [x0, gμ_mid_left] at k0
      rw [x1, gμ_mid_left] at k1
      exact mulNZ hμb heb (by grind)
    · -- e_L ∝ (1, 0): B₂ = m all along w
      have heb : e.b = 0 := by
        rcases J' 0 with ⟨h, -⟩ | ⟨h, -⟩
        · exact absurd h hea
        · exact h
      have hB2 : ∀ κ, rb2 r w κ = mid p := fun κ => by
        rcases J' κ with ⟨h, -⟩ | ⟨-, h⟩
        · exact absurd h hea
        · exact h
      -- so G₂ is affine along w, whose right half is then an axis through the centre
      rcases affine_iff_of (μ₁ := 0) (μ₂ := 1) (x₀ := r.c) (y₀ := r.d) (a := w.c) (b := w.d)
          (fun h => one_ne h.2) hwR ⟨mid p - r.b - r.d, -(w.b + w.d), fun κ => by
            show gμ 0 1 (r.c + κ * w.c) (r.d + κ * w.d) = _
            have s := hB2 κ
            simp only [rb2] at s
            unfold gμ
            grind⟩ with ⟨h, -⟩ | ⟨-, ⟨hwc, -⟩ | ⟨hwd, hrd⟩⟩
      · exact one_ne h
      · -- w_R ∝ (0, 1): μ · F³ = μ_b (r_d + κ w_d + m) moves with κ
        have hwd : w.d ≠ 0 := fun h => hwR ⟨hwc, h⟩
        have k0 := G 0 0
        have k1 := G 1 0
        rw [hμa] at k0 k1
        have y0 : rb2 r w 0 + 0 * e.b = mid p := by rw [hB2]; grind
        have y1 : rb2 r w 1 + 0 * e.b = mid p := by rw [hB2]; grind
        rw [y0, gμ_mid_right, hB2] at k0
        rw [y1, gμ_mid_right, hB2] at k1
        exact mulNZ hμb hwd (by grind)
      · -- the plane is {b = 0, d = m}
        have hwc : w.c ≠ 0 := fun h => hwR ⟨h, hwd⟩
        have hb0 : ∀ κ, r.b + κ * w.b = 0 := fun κ => by
          have s := hB2 κ
          simp only [rb2] at s
          rw [hwd, hrd] at s
          have e2 : mid p + κ * 0 = mid p := by grind
          rw [e2, fold_snd_mid] at s
          grind
        have hrb : r.b = 0 := by have := hb0 0; grind
        have hwb : w.b = 0 := by have := hb0 1; grind
        obtain ⟨δw, hδw⟩ := solve hwc 1
        obtain ⟨δe, hδe⟩ := solve hea 1
        apply bd_plane_three hlR (c₂ := c₂)
        intro a c
        have hx : pl r w e (δw * (c - r.c)) (δe * (a - r.a - δw * (c - r.c) * w.a)) =
            ⟨a, 0, c, mid p⟩ := by
          simp only [pl, St.mk.injEq]
          rw [hrb, hwb, heb, heR.1, heR.2, hwd, hrd]
          refine ⟨by grind, by grind, by grind, by grind⟩
        rw [← hx]
        exact (H _ _).2

/-! ## Planes -/

/-- s·u + t·v. -/
def cmb (s t : F) (u v : St p) : St p :=
  ⟨s * u.a + t * v.a, s * u.b + t * v.b, s * u.c + t * v.c, s * u.d + t * v.d⟩

theorem ln_cmb (r u v : St p) (s t τ : F) : ln r (cmb s t u v) τ = pl r u v (τ * s) (τ * t) := by
  simp only [ln, pl, cmb, St.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

theorem pl_cmb (r u v : St p) (s₁ t₁ s₂ t₂ κ τ : F) :
    pl r (cmb s₁ t₁ u v) (cmb s₂ t₂ u v) κ τ = pl r u v (κ * s₁ + τ * s₂) (κ * t₁ + τ * t₂) := by
  simp only [pl, cmb, St.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

theorem dot_cmb (s t : F) (η ζ x : St p) : dot (cmb s t η ζ) x = s * dot η x + t * dot ζ x := by
  simp only [dot, cmb]; grind

theorem cmb_10 (u v : St p) : cmb 1 0 u v = u := by
  obtain ⟨a, b, c, d⟩ := u
  simp only [cmb, St.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

theorem cmb_01 (u v : St p) : cmb 0 1 u v = v := by
  obtain ⟨a, b, c, d⟩ := v
  simp only [cmb, St.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

/-- **Theorem J5 (planes).**  Three Feistel steps map no plane into a plane, for p > 64. -/
theorem three_steps_no_plane (hp : 64 < p) {r u v η ζ : St p} {e₁ e₂ : F} (huv : Indep u v)
    (hηζ : Indep η ζ)
    (H : ∀ s t, dot η (feistelRound (feistelRound (feistelRound (pl r u v s t)))) = e₁ ∧
      dot ζ (feistelRound (feistelRound (feistelRound (pl r u v s t)))) = e₂) : False := by
  by_cases C1 : u.c = 0 ∧ u.d = 0 ∧ v.c = 0 ∧ v.d = 0
  · exact three_steps_Rfixed huv hηζ C1 H
  by_cases C2 : η.c = 0 ∧ η.d = 0 ∧ ζ.c = 0 ∧ ζ.d = 0
  · exact three_steps_Lfixed huv hηζ C2 H
  -- the degree argument, on a line of the plane with a functional of the target
  have key : ∀ s₀ t₀ α β : F, Good3 (cmb s₀ t₀ u v) (cmb α β η ζ) → False := by
    intro s₀ t₀ α β hG
    refine three_steps_core hp (x₀ := r) (e := α * e₁ + β * e₂) hG (fun τ => ?_)
    rw [ln_cmb, dot_cmb, (H _ _).1, (H _ _).2]
  -- a direction of the plane, and a functional of the target, with a right half
  have hw : ∃ s₀ t₀ : F, ¬((cmb s₀ t₀ u v).c = 0 ∧ (cmb s₀ t₀ u v).d = 0) := by
    by_cases hu : u.c = 0 ∧ u.d = 0
    · exact ⟨0, 1, by rw [cmb_01]; exact fun hv => C1 ⟨hu.1, hu.2, hv.1, hv.2⟩⟩
    · exact ⟨1, 0, by rw [cmb_10]; exact hu⟩
  have hl : ∃ α β : F, ¬((cmb α β η ζ).c = 0 ∧ (cmb α β η ζ).d = 0) := by
    by_cases hη : η.c = 0 ∧ η.d = 0
    · exact ⟨0, 1, by rw [cmb_01]; exact fun hζ => C2 ⟨hη.1, hη.2, hζ.1, hζ.2⟩⟩
    · exact ⟨1, 0, by rw [cmb_10]; exact hη⟩
  by_cases hD : u.c * v.d - u.d * v.c = 0
  · by_cases hD' : η.c * ζ.d - η.d * ζ.c = 0
    · -- both ranks 1: a direction with no right half, and a functional with none
      obtain ⟨α, β, hαβ, k1, k2⟩ := ker2 (p1 := u.c) (p2 := v.c) (q1 := u.d) (q2 := v.d)
        (by grind)
      obtain ⟨α', β', hαβ', k1', k2'⟩ := ker2 (p1 := η.c) (p2 := ζ.c) (q1 := η.d) (q2 := ζ.d)
        (by grind)
      obtain ⟨s₀, t₀, hwR⟩ := hw
      obtain ⟨γ, γ', hlR⟩ := hl
      have heL : ¬((cmb α β u v).a = 0 ∧ (cmb α β u v).b = 0) := fun h =>
        hαβ (huv α β h.1 h.2 k1 k2)
      have hμL : ¬((cmb α' β' η ζ).a = 0 ∧ (cmb α' β' η ζ).b = 0) := fun h =>
        hαβ' (hηζ α' β' h.1 h.2 k1' k2')
      refine three_steps_rank1 (r := r) (w := cmb s₀ t₀ u v) (e := cmb α β u v)
        (μ := cmb α' β' η ζ) (l := cmb γ γ' η ζ) (c₁ := α' * e₁ + β' * e₂)
        (c₂ := γ * e₁ + γ' * e₂) ⟨k1, k2⟩ heL hwR ⟨k1', k2'⟩ hμL hlR (fun κ τ => ?_)
      rw [pl_cmb, dot_cmb, dot_cmb, (H _ _).1, (H _ _).2]
      exact ⟨rfl, rfl⟩
    · -- the target's right halves are independent: its functional can have right half (1, 0)
      -- or (0, 1), whichever sees the top
      obtain ⟨s₀, t₀, hR⟩ := hw
      obtain ⟨k, hk⟩ := sees_axis (sq1n_ne 3 (z := ((cmb s₀ t₀ u v).c, (cmb s₀ t₀ u v).d)) hR)
      obtain ⟨δ, hδ⟩ := solve hD' 1
      apply key s₀ t₀ (δ * (k.1 * ζ.d - k.2 * ζ.c)) (δ * (η.c * k.2 - η.d * k.1))
      left
      have e3 : (cmb (δ * (k.1 * ζ.d - k.2 * ζ.c)) (δ * (η.c * k.2 - η.d * k.1)) η ζ).c = k.1 := by
        simp only [cmb]; grind
      have e4 : (cmb (δ * (k.1 * ζ.d - k.2 * ζ.c)) (δ * (η.c * k.2 - η.d * k.1)) η ζ).d = k.2 := by
        simp only [cmb]; grind
      rw [e3, e4]
      exact hk
  · -- the plane's right halves cover 𝔽ₚ²: its line can have right half (1, 0) or (2, 1)
    obtain ⟨α, β, hR⟩ := hl
    obtain ⟨δ, hδ⟩ := solve hD 1
    have dir : ∀ z₁ z₂ : F, ∃ s₀ t₀ : F, (cmb s₀ t₀ u v).c = z₁ ∧ (cmb s₀ t₀ u v).d = z₂ :=
      fun z₁ z₂ => ⟨δ * (z₁ * v.d - z₂ * v.c), δ * (u.c * z₂ - u.d * z₁),
        by simp only [cmb]; grind, by simp only [cmb]; grind⟩
    by_cases hc : (cmb α β η ζ).c = 0
    · have hd : (cmb α β η ζ).d ≠ 0 := fun h => hR ⟨hc, h⟩
      obtain ⟨s₀, t₀, h1, h2⟩ := dir 2 1
      apply key s₀ t₀ α β
      left
      rw [h1, h2]
      exact sees_im hc hd (im_sq3_21 (by omega))
    · obtain ⟨s₀, t₀, h1, h2⟩ := dir 1 0
      apply key s₀ t₀ α β
      left
      rw [h1, h2]
      exact sees_10 hc 3

/-! ## Four steps: lines and hyperplanes

The same argument one step further: along a line with moving R, L₄ − m and R₄ − m have degrees
8 and 16 (tops ζ⁸, ζ¹⁶); with R fixed, 4 and 8 (tops η⁴, η⁸).  Sixteen sign patterns give a
product of degree at most 256. -/

theorem sqs4_pm {σ₁ σ₂ σ₃ σ₄ : F} (h₁ : σ₁ = 1 ∨ σ₁ = -1) (h₂ : σ₂ = 1 ∨ σ₂ = -1)
    (h₃ : σ₃ = 1 ∨ σ₃ = -1) (h₄ : σ₄ = 1 ∨ σ₄ = -1) (z : F × F) :
    ∃ s, (s = 1 ∨ s = -1) ∧
      sqs σ₄ (sqs σ₃ (sqs σ₂ (sqs σ₁ z))) = ((sq1n 4 z).1, s * (sq1n 4 z).2) := by
  obtain ⟨s, hs, e⟩ := sqs3_pm h₁ h₂ h₃ z
  refine ⟨σ₄ * s, pm_mul h₄ hs, ?_⟩
  rw [e, sqs_pm h₄ hs]; rfl

/-- As `Good3`, one squaring further. -/
def Good4 (u l : St p) : Prop :=
  Sees (l.c, l.d) (sq1n 4 (u.c, u.d)) ∨
    (l.c = 0 ∧ l.d = 0 ∧ Sees (l.a, l.b) (sq1n 3 (u.c, u.d))) ∨
    (u.c = 0 ∧ u.d = 0 ∧ Sees (l.c, l.d) (sq1n 3 (u.a, u.b))) ∨
    (u.c = 0 ∧ u.d = 0 ∧ l.c = 0 ∧ l.d = 0 ∧ Sees (l.a, l.b) (sq1n 2 (u.a, u.b)))

/-- l · F⁴ − e along the line x₀ + t·u, with the four signs fixed. -/
def q4 (l : St p) (e : F) (x₀ u : St p) (σ₁ σ₂ σ₃ σ₄ : F) : List F :=
  lin4 l.a l.b l.c l.d e (fwd4 σ₁ σ₂ σ₃ σ₄ (lh0 x₀ u) (lh1 x₀ u)).1.1
    (fwd4 σ₁ σ₂ σ₃ σ₄ (lh0 x₀ u) (lh1 x₀ u)).1.2 (fwd4 σ₁ σ₂ σ₃ σ₄ (lh0 x₀ u) (lh1 x₀ u)).2.1
    (fwd4 σ₁ σ₂ σ₃ σ₄ (lh0 x₀ u) (lh1 x₀ u)).2.2

theorem q4_exact {u l : St p} (hG : Good4 u l) (e : F) (x₀ : St p) {σ₁ σ₂ σ₃ σ₄ : F}
    (h₁ : σ₁ = 1 ∨ σ₁ = -1) (h₂ : σ₂ = 1 ∨ σ₂ = -1) (h₃ : σ₃ = 1 ∨ σ₃ = -1)
    (h₄ : σ₄ = 1 ∨ σ₄ = -1) :
    ∃ d, d ≤ 16 ∧ Exact (q4 l e x₀ u σ₁ σ₂ σ₃ σ₄) d := by
  rcases hG with hS | ⟨hlc, hld, hS⟩ | ⟨huc, hud, hS⟩ | ⟨huc, hud, hlc, hld, hS⟩
  · obtain ⟨t4a, t4b, t5a, t5b⟩ := fwd4_topA σ₁ σ₂ σ₃ σ₄ x₀.a u.a x₀.b u.b x₀.c u.c x₀.d u.d
    obtain ⟨s, hs, hW⟩ := sqs4_pm h₁ h₂ h₃ h₄ (u.c, u.d)
    rw [hW] at t5a t5b
    have T := lin4_top_R (DegLe.of_sub_const t4a.deg) (DegLe.of_sub_const t4b.deg)
      (t5a.of_cs3 (by omega)) (t5b.of_cs3 (by omega)) (by omega) l.a l.b l.c l.d e
    exact ⟨16, Nat.le_refl _, T.exact (hS.pm hs)⟩
  · obtain ⟨t4a, t4b, -, -⟩ := fwd4_topA σ₁ σ₂ σ₃ σ₄ x₀.a u.a x₀.b u.b x₀.c u.c x₀.d u.d
    obtain ⟨s, hs, hW⟩ := sqs3_pm h₁ h₂ h₃ (u.c, u.d)
    rw [hW] at t4a t4b
    have T := lin4_top_L (P₃ := (fwd4 σ₁ σ₂ σ₃ σ₄ (lh0 x₀ u) (lh1 x₀ u)).2.1)
      (P₄ := (fwd4 σ₁ σ₂ σ₃ σ₄ (lh0 x₀ u) (lh1 x₀ u)).2.2)
      (t4a.of_cs3 (by omega)) (t4b.of_cs3 (by omega)) (by omega) l.a l.b e
    refine ⟨8, by omega, ?_⟩
    unfold q4
    rw [hlc, hld]
    exact T.exact (hS.pm hs)
  · have e1 : lh1 x₀ u = ([x₀.c, 0], [x₀.d, 0]) := by simp only [lh1, huc, hud]
    obtain ⟨t4a, t4b, t5a, t5b⟩ := fwd4_topB σ₁ σ₂ σ₃ σ₄ x₀.a u.a x₀.b u.b x₀.c x₀.d
    obtain ⟨s, hs, hW⟩ := sqs3_pm h₂ h₃ h₄ (u.a, u.b)
    rw [hW] at t5a t5b
    have T := lin4_top_R (DegLe.of_sub_const t4a.deg) (DegLe.of_sub_const t4b.deg)
      (t5a.of_cs3 (by omega)) (t5b.of_cs3 (by omega)) (by omega) l.a l.b l.c l.d e
    refine ⟨8, by omega, ?_⟩
    unfold q4
    rw [e1]
    exact T.exact (hS.pm hs)
  · have e1 : lh1 x₀ u = ([x₀.c, 0], [x₀.d, 0]) := by simp only [lh1, huc, hud]
    obtain ⟨t4a, t4b, -, -⟩ := fwd4_topB σ₁ σ₂ σ₃ σ₄ x₀.a u.a x₀.b u.b x₀.c x₀.d
    obtain ⟨s, hs, hW⟩ := sqs2_pm h₂ h₃ (u.a, u.b)
    rw [hW] at t4a t4b
    have T := lin4_top_L
      (P₃ := (fwd4 σ₁ σ₂ σ₃ σ₄ (lh0 x₀ u) ([x₀.c, 0], [x₀.d, 0])).2.1)
      (P₄ := (fwd4 σ₁ σ₂ σ₃ σ₄ (lh0 x₀ u) ([x₀.c, 0], [x₀.d, 0])).2.2)
      (t4a.of_cs3 (by omega)) (t4b.of_cs3 (by omega)) (by omega) l.a l.b e
    refine ⟨4, by omega, ?_⟩
    unfold q4
    rw [e1, hlc, hld]
    exact T.exact (hS.pm hs)

/-- **The four-step degree argument**, for p > 256. -/
theorem four_steps_core (hp : 256 < p) {x₀ u l : St p} {e : F} (hG : Good4 u l)
    (H : ∀ t, dot l (feistel4 (ln x₀ u t)) = e) : False := by
  obtain ⟨d, hd, hE⟩ := Exact.both
    (f := fun σ₁ => both fun σ₂ => both fun σ₃ => both fun σ₄ => q4 l e x₀ u σ₁ σ₂ σ₃ σ₄)
    (fun σ₁ h₁ => Exact.both (f := fun σ₂ => both fun σ₃ => both fun σ₄ => q4 l e x₀ u σ₁ σ₂ σ₃ σ₄)
      (fun σ₂ h₂ => Exact.both (f := fun σ₃ => both fun σ₄ => q4 l e x₀ u σ₁ σ₂ σ₃ σ₄)
        (fun σ₃ h₃ => Exact.both (f := fun σ₄ => q4 l e x₀ u σ₁ σ₂ σ₃ σ₄)
          (fun σ₄ h₄ => q4_exact hG e x₀ h₁ h₂ h₃ h₄))))
  have hz : ∀ t, peval (both fun σ₁ => both fun σ₂ => both fun σ₃ => both fun σ₄ =>
      q4 l e x₀ u σ₁ σ₂ σ₃ σ₄) t = 0 := by
    intro t
    obtain ⟨σ₁, σ₂, σ₃, σ₄, h₁, h₂, h₃, h₄, hF⟩ := fwd4_eval (lh0 x₀ u) (lh1 x₀ u) t
    have k := H t
    rw [ln_eval, hF] at k
    refine peval_both_zero
      (f := fun σ₁ => both fun σ₂ => both fun σ₃ => both fun σ₄ => q4 l e x₀ u σ₁ σ₂ σ₃ σ₄) h₁ ?_
    refine peval_both_zero
      (f := fun σ₂ => both fun σ₃ => both fun σ₄ => q4 l e x₀ u σ₁ σ₂ σ₃ σ₄) h₂ ?_
    refine peval_both_zero (f := fun σ₃ => both fun σ₄ => q4 l e x₀ u σ₁ σ₂ σ₃ σ₄) h₃ ?_
    refine peval_both_zero (f := fun σ₄ => q4 l e x₀ u σ₁ σ₂ σ₃ σ₄) h₄ ?_
    show peval (q4 l e x₀ u σ₁ σ₂ σ₃ σ₄) t = 0
    unfold q4
    rw [peval_lin4]
    generalize fwd4 σ₁ σ₂ σ₃ σ₄ (lh0 x₀ u) (lh1 x₀ u) = W at k ⊢
    unfold dot at k
    dsimp only at k
    grind
  have := hE.p_le hz
  omega

/-- Im((2 + i)¹⁶) = 2·527·336 = 2⁵·3·7·17·31. -/
theorem im_sq4_21 (hp : 31 < p) : (sq1n 4 ((2 : F), (1 : F))).2 ≠ 0 := by
  have h17 : (17 : F) ≠ 0 := by
    intro h
    have h' := congrArg Fin.val h
    have : (17 : Fin p).val = 17 := by show (Fin.ofNat p 17).val = 17; exact val_ofNat_lt (by omega)
    rw [this] at h'
    simp at h'
  have h31 : (31 : F) ≠ 0 := by
    intro h
    have h' := congrArg Fin.val h
    have : (31 : Fin p).val = 31 := by show (Fin.ofNat p 31).val = 31; exact val_ofNat_lt hp
    rw [this] at h'
    simp at h'
  have e : (sq1n 4 ((2 : F), (1 : F))).2 =
      2 * (2 * (2 * (2 * (2 * (3 * (7 * (17 * 31))))))) := by
    simp only [sq1n, sq1, sqs]; grind
  rw [e]
  exact mulNZ two_ne (mulNZ two_ne (mulNZ two_ne (mulNZ two_ne (mulNZ two_ne (mulNZ three_ne
    (mulNZ (seven_ne_of (by omega)) (mulNZ h17 h31)))))))

/-- **Theorem J6 (lines).**  Four Feistel steps map no line into a line, for p > 256. -/
theorem four_steps_no_line (hp : 256 < p) {r u s w : St p} (hu : NZ u)
    (H : ∀ t, ∃ τ, feistel4 (ln r u t) = ln s w τ) : False := by
  obtain ⟨l, hlw, hG⟩ : ∃ l : St p, dot l w = 0 ∧ Good4 u l := by
    by_cases hR : u.c = 0 ∧ u.d = 0
    · have hL : ¬((u.a, u.b).1 = 0 ∧ (u.a, u.b).2 = 0) := fun hL =>
        hu ⟨hL.1, hL.2, hR.1, hR.2⟩
      by_cases hwL : w.a = 0 ∧ w.b = 0
      · obtain ⟨k, hk⟩ := sees_axis (sq1n_ne 2 hL)
        exact ⟨⟨k.1, k.2, 0, 0⟩, by unfold dot; dsimp only; rw [hwL.1, hwL.2]; grind,
          Or.inr (Or.inr (Or.inr ⟨hR.1, hR.2, rfl, rfl, hk⟩))⟩
      · obtain ⟨k, hk⟩ := sees_axis (sq1n_ne 3 hL)
        obtain ⟨x, y, hxy⟩ := solve2 hwL (-(k.1 * w.c + k.2 * w.d))
        exact ⟨⟨x, y, k.1, k.2⟩, by unfold dot; dsimp only; grind,
          Or.inr (Or.inr (Or.inl ⟨hR.1, hR.2, hk⟩))⟩
    · have hR' : ¬((u.c, u.d).1 = 0 ∧ (u.c, u.d).2 = 0) := hR
      by_cases hwL : w.a = 0 ∧ w.b = 0
      · obtain ⟨k, hk⟩ := sees_axis (sq1n_ne 3 hR')
        exact ⟨⟨k.1, k.2, 0, 0⟩, by unfold dot; dsimp only; rw [hwL.1, hwL.2]; grind,
          Or.inr (Or.inl ⟨rfl, rfl, hk⟩)⟩
      · obtain ⟨k, hk⟩ := sees_axis (sq1n_ne 4 hR')
        obtain ⟨x, y, hxy⟩ := solve2 hwL (-(k.1 * w.c + k.2 * w.d))
        exact ⟨⟨x, y, k.1, k.2⟩, by unfold dot; dsimp only; grind, Or.inl hk⟩
  refine four_steps_core hp (x₀ := r) (u := u) (l := l) (e := dot l s) hG (fun t => ?_)
  obtain ⟨τ, hτ⟩ := H t
  rw [hτ]
  unfold dot ln at *
  dsimp only at *
  grind

/-- **Theorem J6 (hyperplanes).**  Four Feistel steps map no hyperplane into a hyperplane, for
p > 256. -/
theorem four_steps_no_hyperplane (hp : 256 < p) {h η : St p} {c e : F} (hh : NZ h) (hη : NZ η)
    (H : ∀ x, dot h x = c → dot η (feistel4 x) = e) : False := by
  obtain ⟨x₀, hx₀⟩ := exists_dot hh c
  obtain ⟨u, hu, hG⟩ : ∃ u : St p, dot h u = 0 ∧ Good4 u η := by
    by_cases hL : h.a = 0 ∧ h.b = 0
    · have hu0 : ∀ y₁ y₂ : F, dot h ⟨y₁, y₂, 0, 0⟩ = 0 := fun y₁ y₂ => by
        unfold dot; dsimp only; rw [hL.1, hL.2]; grind
      by_cases hR : η.c = 0 ∧ η.d = 0
      · by_cases ha : η.a = 0
        · have hb : η.b ≠ 0 := fun hb => hη ⟨ha, hb, hR.1, hR.2⟩
          exact ⟨⟨2, 1, 0, 0⟩, hu0 2 1,
            Or.inr (Or.inr (Or.inr ⟨rfl, rfl, hR.1, hR.2, sees_im ha hb im_sq2_21⟩))⟩
        · exact ⟨⟨1, 0, 0, 0⟩, hu0 1 0,
            Or.inr (Or.inr (Or.inr ⟨rfl, rfl, hR.1, hR.2, sees_10 ha 2⟩))⟩
      · by_cases hc : η.c = 0
        · have hd : η.d ≠ 0 := fun hd => hR ⟨hc, hd⟩
          exact ⟨⟨2, 1, 0, 0⟩, hu0 2 1, Or.inr (Or.inr (Or.inl ⟨rfl, rfl,
            sees_im hc hd (im_sq3_21 (by omega))⟩))⟩
        · exact ⟨⟨1, 0, 0, 0⟩, hu0 1 0, Or.inr (Or.inr (Or.inl ⟨rfl, rfl, sees_10 hc 3⟩))⟩
    · have hu0 : ∀ z₁ z₂ : F, ∃ x y : F, dot h ⟨x, y, z₁, z₂⟩ = 0 := fun z₁ z₂ => by
        obtain ⟨x, y, hxy⟩ := solve2 hL (-(h.c * z₁ + h.d * z₂))
        exact ⟨x, y, by unfold dot; dsimp only; grind⟩
      by_cases hR : η.c = 0 ∧ η.d = 0
      · by_cases ha : η.a = 0
        · have hb : η.b ≠ 0 := fun hb => hη ⟨ha, hb, hR.1, hR.2⟩
          obtain ⟨x, y, hxy⟩ := hu0 2 1
          exact ⟨⟨x, y, 2, 1⟩, hxy, Or.inr (Or.inl ⟨hR.1, hR.2,
            sees_im ha hb (im_sq3_21 (by omega))⟩)⟩
        · obtain ⟨x, y, hxy⟩ := hu0 1 0
          exact ⟨⟨x, y, 1, 0⟩, hxy, Or.inr (Or.inl ⟨hR.1, hR.2, sees_10 ha 3⟩)⟩
      · by_cases hc : η.c = 0
        · have hd : η.d ≠ 0 := fun hd => hR ⟨hc, hd⟩
          obtain ⟨x, y, hxy⟩ := hu0 2 1
          exact ⟨⟨x, y, 2, 1⟩, hxy, Or.inl (sees_im hc hd (im_sq4_21 (by omega)))⟩
        · obtain ⟨x, y, hxy⟩ := hu0 1 0
          exact ⟨⟨x, y, 1, 0⟩, hxy, Or.inl (sees_10 hc 4)⟩
  refine four_steps_core hp (x₀ := x₀) (u := u) (l := η) (e := e) hG (fun t => H _ ?_)
  unfold dot ln at *
  dsimp only at *
  grind

/-! ## MonsterHash v1.0 -/

/-- **Theorem J5 at 2¹²⁷ − 1, lines.** -/
theorem v10_three_steps_no_line {r u s w : St P127} (hu : NZ u)
    (H : ∀ t, ∃ τ, feistelRound (feistelRound (feistelRound (ln r u t))) = ln s w τ) : False :=
  three_steps_no_line (by decide) hu H

/-- **Theorem J5 at 2¹²⁷ − 1, planes.** -/
theorem v10_three_steps_no_plane {r u v η ζ : St P127} {e₁ e₂ : Fin P127} (huv : Indep u v)
    (hηζ : Indep η ζ)
    (H : ∀ s t, dot η (feistelRound (feistelRound (feistelRound (pl r u v s t)))) = e₁ ∧
      dot ζ (feistelRound (feistelRound (feistelRound (pl r u v s t)))) = e₂) : False :=
  three_steps_no_plane (by decide) huv hηζ H

/-- **Theorem J5 at 2¹²⁷ − 1, hyperplanes.** -/
theorem v10_three_steps_no_hyperplane {h η : St P127} {c e : Fin P127} (hh : NZ h) (hη : NZ η)
    (H : ∀ x, dot h x = c → dot η (feistelRound (feistelRound (feistelRound x))) = e) : False :=
  three_steps_no_hyperplane (by decide) hh hη H

/-- **Theorem J6 at 2¹²⁷ − 1, lines.** -/
theorem v10_four_steps_no_line {r u s w : St P127} (hu : NZ u)
    (H : ∀ t, ∃ τ, feistel4 (ln r u t) = ln s w τ) : False :=
  four_steps_no_line (by decide) hu H

/-- **Theorem J6 at 2¹²⁷ − 1, hyperplanes.** -/
theorem v10_four_steps_no_hyperplane {h η : St P127} {c e : Fin P127} (hh : NZ h) (hη : NZ η)
    (H : ∀ x, dot h x = c → dot η (feistel4 x) = e) : False :=
  four_steps_no_hyperplane (by decide) hh hη H

end MonsterHash.Shape
