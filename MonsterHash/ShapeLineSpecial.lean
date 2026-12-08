/-
Theorem K, lines: the special directions.

`ShapeLine.lean` handles every line whose (c, d)-direction ζ has ζ¹⁶ ∉ 𝔽ₚ.  Here the line's
direction may be special, and we use more of the polynomials than their tops.  Write
R₂ − m = U + iW and R₃ − m = X + iY (real polynomials in the line's parameter, signs fixed).

* If X or Y had degree at most 4, then U² − W² or U·W would have degree at most 4, so one of
  U, W, U − W, U + W would be constant: R₂ − m would stay on a line of direction
  ω ∈ {1, i, 1 + i, 1 − i}.  Its four nonconstant coefficients then force ζ ∥ ω and, through the
  top, ζ⁴ ∥ ω; together these make ζ real (`para_chain`, `para_zeta`).
* So when the line's d-direction is nonzero, X and Y both have degree 5 to 8, and a′ and
  c′ − 143·a′ have exact degrees 2(deg X + deg Y) and deg X + 2·deg Y, for every sign pattern
  (`ag_exact_var`).  No nonzero combination of them is constant.

The horizontal direction (d fixed, c moving) is handled below by a half-line count; the lines
with (c, d) fixed are in `ShapeLineFixed.lean`.
-/
import MonsterHash.ShapeLine

namespace MonsterHash.Shape
open MonsterHash MonsterHash.Fold MonsterHash.Round MonsterHash.Poly MonsterHash.PolyAlg

set_option linter.unusedSectionVars false

variable {p : Nat} [NeZero p] [Modulus p]
local notation "F" => Fin p

/-! ## Coefficients from values -/

theorem peval_split (q : List F) (t : F) : peval q t = coeff q 0 + t * peval (q.drop 1) t := by
  cases q with
  | nil => simp only [peval_nil, coeff_nil, List.drop_nil]; grind
  | cons a r => simp only [peval_cons, coeff_cons_zero, List.drop_succ_cons, List.drop_zero]

theorem coeff_drop1 (q : List F) (k : Nat) : coeff (q.drop 1) k = coeff q (k + 1) := by
  cases q with
  | nil => simp only [coeff_nil, List.drop_nil]
  | cons a r => simp only [coeff_cons_succ, List.drop_succ_cons, List.drop_zero]

theorem DegLe.drop1 {q : List F} {n : Nat} (h : DegLe q (n + 1)) : DegLe (q.drop 1) n :=
  fun k hk => by rw [coeff_drop1]; exact h (k + 1) (by omega)

theorem peval_deg0 {q : List F} (h : DegLe q 0) (t : F) : peval q t = coeff q 0 := by
  rw [peval_split, peval_allzero (q.drop 1) (fun k => by rw [coeff_drop1]; exact h (k + 1) (by omega))]
  grind

theorem peval_deg2 {q : List F} (h : DegLe q 2) (t : F) :
    peval q t = coeff q 0 + t * (coeff q 1 + t * coeff q 2) := by
  rw [peval_split, peval_split (q.drop 1),
    peval_deg0 (DegLe.drop1 (n := 0) (DegLe.drop1 (n := 1) h)) t, coeff_drop1, coeff_drop1,
    coeff_drop1]

/-- A polynomial of degree below p that vanishes everywhere has no nonzero coefficient. -/
theorem allzero_of_vanish : ∀ (n : Nat) (q : List F), DegLe q n → n < p →
    (∀ t, peval q t = 0) → ∀ k, coeff q k = 0
  | 0, q, hd, hp, hz, k => by
      by_cases h0 : coeff q 0 = 0
      · cases k with
        | zero => exact h0
        | succ k => exact hd (k + 1) (by omega)
      · exact absurd (Exact.p_le ⟨hd, h0⟩ hz) (by omega)
  | n + 1, q, hd, hp, hz, k => by
      by_cases h0 : coeff q (n + 1) = 0
      · refine allzero_of_vanish n q (fun j hj => ?_) (by omega) hz k
        rcases Nat.lt_or_ge (n + 1) j with h | h
        · exact hd j h
        · have : j = n + 1 := by omega
          subst this; exact h0
      · exact absurd (Exact.p_le ⟨hd, h0⟩ hz) (by omega)

/-- Two polynomials of degree below p with the same values have the same coefficients. -/
theorem coeff_eq_of_peval {P Q : List F} {n : Nat} (hP : DegLe P n) (hQ : DegLe Q n) (hn : n < p)
    (h : ∀ t, peval P t = peval Q t) (k : Nat) : coeff P k = coeff Q k := by
  have := allzero_of_vanish n (psub P Q) (hP.sub hQ) hn (fun t => by rw [peval_psub, h t]; grind) k
  rw [coeff_psub] at this; grind

theorem exact_unique {q : List F} {a b : Nat} (ha : Exact q a) (hb : Exact q b) : a = b := by
  rcases Nat.lt_trichotomy a b with h | h | h
  · exact absurd (ha.deg b h) hb.top
  · exact h
  · exact absurd (hb.deg a h) ha.top

/-- A polynomial of degree at most n but not at most k has an exact degree in (k, n]. -/
theorem exists_exact {q : List F} {k : Nat} (hk : ¬DegLe q k) :
    ∀ n, DegLe q n → ∃ a, k < a ∧ a ≤ n ∧ Exact q a
  | 0, hd => absurd (hd.mono (Nat.zero_le k)) hk
  | n + 1, hd => by
      by_cases h0 : coeff q (n + 1) = 0
      · obtain ⟨a, h1, h2, h3⟩ := exists_exact hk n (fun j hj => by
          rcases Nat.lt_or_ge (n + 1) j with h | h
          · exact hd j h
          · have : j = n + 1 := by omega
            subst this; exact h0)
        exact ⟨a, h1, by omega, h3⟩
      · refine ⟨n + 1, ?_, Nat.le_refl _, ⟨hd, h0⟩⟩
        apply Classical.byContradiction
        intro hle
        exact hk (hd.mono (by omega))

/-- Exact degree n > k contradicts degree at most k. -/
theorem exact_not_degLe {q : List F} {n k : Nat} (h : Exact q n) (hk : k < n) : ¬DegLe q k :=
  fun hd => h.top (hd n hk)

/-- Degree at most n for a sum whose first part has degree at most n gives it for the second. -/
theorem degLe_of_padd {q r : List F} {n : Nat} (h : DegLe (padd q r) n) (hq : DegLe q n) :
    DegLe r n := fun k hk => by
  have := h k hk; rw [coeff_padd, hq k hk] at this; grind

/-! ## Lines through a point in 𝔽ₚ[i]

Points of 𝔽ₚ² are read as elements of 𝔽ₚ[i].  `cross ω z = 0` says z is a multiple of ω. -/

/-- ω₁·z₂ − ω₂·z₁. -/
def cross (ω z : F × F) : F := ω.1 * z.2 - ω.2 * z.1

/-- The four nonconstant coefficients of R₂ − m, when R₁ − m = A·t² + B·t + C, R₀ moves along
ζ, and the second fold's sign is σ: t⁴, t³, t², t¹. -/
def K4 (σ : F) (A : F × F) : F × F := (A.1 * A.1 - A.2 * A.2, σ * (2 * A.1 * A.2))
def K3 (σ : F) (A B : F × F) : F × F :=
  (2 * (A.1 * B.1 - A.2 * B.2), σ * (2 * (A.1 * B.2 + A.2 * B.1)))
def K2 (σ : F) (A B C : F × F) : F × F :=
  (B.1 * B.1 - B.2 * B.2 + 2 * (A.1 * C.1 - A.2 * C.2) + A.1,
   σ * (2 * B.1 * B.2 + 2 * (A.1 * C.2 + A.2 * C.1)) + A.2)
def K1 (σ : F) (B C ζ : F × F) : F × F :=
  (2 * (B.1 * C.1 - B.2 * C.2) + B.1 + ζ.1, σ * (2 * (B.1 * C.2 + B.2 * C.1)) + B.2 + ζ.2)

theorem ne_zero_of_sumsq {x y : F} (h : x * x + y * y ≠ 0) : x ≠ 0 ∨ y ≠ 0 := by
  apply Classical.byContradiction
  intro hc
  exact h (by
    have hx : x = 0 := Classical.byContradiction fun hx => hc (Or.inl hx)
    have hy : y = 0 := Classical.byContradiction fun hy => hc (Or.inr hy)
    rw [hx, hy]; grind)

theorem sumsq_ne {x y : F} (h : x ≠ 0 ∨ y ≠ 0) : x * x + y * y ≠ 0 := fun h0 => by
  obtain ⟨hx, hy⟩ := (Modulus.good (p := p)).sumsq x y h0
  rcases h with h | h <;> contradiction

/-- If u ≠ 0 and both P and Q are multiples of u, then P and Q are multiples of each other. -/
theorem cross_trans {u P Q : F × F} (hu : u.1 ≠ 0 ∨ u.2 ≠ 0) (h1 : cross u P = 0)
    (h2 : cross u Q = 0) : cross P Q = 0 := by
  simp only [cross] at h1 h2 ⊢
  have e1 : u.1 * (P.1 * Q.2 - P.2 * Q.1) = 0 := by
    have : u.1 * (P.1 * Q.2 - P.2 * Q.1) =
        P.1 * (u.1 * Q.2 - u.2 * Q.1) - Q.1 * (u.1 * P.2 - u.2 * P.1) := by grind
    rw [this, h1, h2]; grind
  have e2 : u.2 * (P.1 * Q.2 - P.2 * Q.1) = 0 := by
    have : u.2 * (P.1 * Q.2 - P.2 * Q.1) =
        P.2 * (u.1 * Q.2 - u.2 * Q.1) - Q.2 * (u.1 * P.2 - u.2 * P.1) := by grind
    rw [this, h1, h2]; grind
  rcases hu with h | h
  · exact cancelL h e1
  · exact cancelL h e2

/-- **The chain.**  If the four nonconstant coefficients of R₂ − m are all multiples of ω ≠ 0,
then so is ζ. -/
theorem para_chain {σ : F} (hσ : σ = 1 ∨ σ = -1) {A B C ζ ω : F × F}
    (hA : A.1 * A.1 + A.2 * A.2 ≠ 0) (hω : ω.1 ≠ 0 ∨ ω.2 ≠ 0)
    (e4 : cross ω (K4 σ A) = 0) (e3 : cross ω (K3 σ A B) = 0) (e2 : cross ω (K2 σ A B C) = 0)
    (e1 : cross ω (K1 σ B C ζ) = 0) : cross ω ζ = 0 := by
  have hσσ : σ * σ = 1 := by rcases hσ with rfl | rfl <;> grind
  let ω' : F × F := (ω.1, σ * ω.2)
  have hω' : ω'.1 ≠ 0 ∨ ω'.2 ≠ 0 := by
    rcases hω with h | h
    · exact Or.inl h
    · right; intro h0; apply h
      have : σ * (σ * ω.2) = 0 := by show σ * ω'.2 = 0; rw [h0]; grind
      rw [← this]; grind
  let P : F × F := (A.1 * A.1 - A.2 * A.2, 2 * A.1 * A.2)
  let Q : F × F := (A.1 * B.1 - A.2 * B.2, A.1 * B.2 + A.2 * B.1)
  let BB : F × F := (B.1 * B.1 - B.2 * B.2, 2 * B.1 * B.2)
  have s4 : cross ω' P = 0 := by
    simp only [cross, K4] at e4 ⊢
    have : ω.1 * (2 * A.1 * A.2) - σ * ω.2 * (A.1 * A.1 - A.2 * A.2) =
        σ * (ω.1 * (σ * (2 * A.1 * A.2)) - ω.2 * (A.1 * A.1 - A.2 * A.2)) := by grind
    show ω.1 * (2 * A.1 * A.2) - σ * ω.2 * (A.1 * A.1 - A.2 * A.2) = 0
    rw [this, e4]; grind
  have s3 : cross ω' Q = 0 := by
    simp only [cross, K3] at e3 ⊢
    have h2 : (2 : F) * (ω.1 * (A.1 * B.2 + A.2 * B.1) - σ * ω.2 * (A.1 * B.1 - A.2 * B.2)) =
        σ * (ω.1 * (σ * (2 * (A.1 * B.2 + A.2 * B.1))) - ω.2 * (2 * (A.1 * B.1 - A.2 * B.2))) := by
      grind
    rw [e3] at h2
    show ω.1 * (A.1 * B.2 + A.2 * B.1) - σ * ω.2 * (A.1 * B.1 - A.2 * B.2) = 0
    exact cancelL two_ne (by rw [h2]; grind)
  have sPQ : cross P Q = 0 := cross_trans hω' s4 s3
  have sAB : A.1 * B.2 - A.2 * B.1 = 0 := by
    have : cross P Q = (A.1 * A.1 + A.2 * A.2) * (A.1 * B.2 - A.2 * B.1) := by
      simp only [cross]; grind
    rw [this] at sPQ; exact cancelL hA sPQ
  have hP : P.1 ≠ 0 ∨ P.2 ≠ 0 := by
    apply ne_zero_of_sumsq
    have : P.1 * P.1 + P.2 * P.2 = (A.1 * A.1 + A.2 * A.2) * (A.1 * A.1 + A.2 * A.2) := by
      show (A.1 * A.1 - A.2 * A.2) * (A.1 * A.1 - A.2 * A.2) + 2 * A.1 * A.2 * (2 * A.1 * A.2) = _
      grind
    rw [this]; intro h0; exact hA (cancelL hA h0)
  have sPB : cross P BB = 0 := by
    have : cross P BB = 2 * (A.1 * B.1 + A.2 * B.2) * (A.1 * B.2 - A.2 * B.1) := by
      simp only [cross]; grind
    rw [this, sAB]; grind
  have sBB : cross ω' BB = 0 := by
    have h1 : cross P ω' = 0 := by simp only [cross] at s4 ⊢; grind
    exact cross_trans hP h1 sPB
  -- T = σ-image of 2AC, plus A
  let T : F × F := (2 * (A.1 * C.1 - A.2 * C.2) + A.1, σ * (2 * (A.1 * C.2 + A.2 * C.1)) + A.2)
  have sT : cross ω T = 0 := by
    have : cross ω (K2 σ A B C) = σ * cross ω' BB + cross ω T := by
      simp only [cross, K2]; grind
    rw [sBB, e2] at this; grind
  let T' : F × F :=
    (2 * (-A.2 * C.1 - A.1 * C.2) + -A.2, σ * (2 * (-A.2 * C.2 + A.1 * C.1)) + A.1)
  have key : (A.1 * A.1 + A.2 * A.2) * cross ω (K1 σ B C ζ) =
      (A.1 * B.1 + A.2 * B.2) * cross ω T + (A.1 * B.2 - A.2 * B.1) * cross ω T' +
        (A.1 * A.1 + A.2 * A.2) * cross ω ζ := by
    simp only [cross, K1]; grind
  rw [e1, sT, sAB] at key
  exact cancelL hA (by grind)

theorem pow4_zero {x : F} (h : x * x * (x * x) = 0) : x = 0 := by
  have h1 : x * x = 0 := by
    rcases (Modulus.good (p := p)).dom _ _ h with h | h <;> exact h
  rcases (Modulus.good (p := p)).dom _ _ h1 with h | h <;> exact h

/-- **Then ζ is real.**  With R₁'s top A = ζ² (up to conjugation): if ζ and R₂'s top are both
multiples of ω ∈ {1, i, 1 + i, 1 − i}, the d-direction ζ.2 is 0. -/
theorem para_zeta {σ₁ σ₂ : F} (h₁ : σ₁ = 1 ∨ σ₁ = -1) (h₂ : σ₂ = 1 ∨ σ₂ = -1) {ζ ω : F × F}
    (hω : ω = (0, 1) ∨ ω = (1, 0) ∨ ω = (1, 1) ∨ ω = (1, -1))
    (e4 : cross ω (K4 σ₂ (sqs σ₁ ζ)) = 0) (hc : cross ω ζ = 0) : ζ.2 = 0 := by
  have h4 : (4 : F) ≠ 0 := Modulus.four_ne_zero
  rcases hω with rfl | rfl | rfl | rfl <;> simp only [cross, K4, sqs] at e4 hc
  · have hz1 : ζ.1 = 0 := by grind
    rw [hz1] at e4
    exact pow4_zero (by grind)
  · grind
  · have e : ζ.2 = ζ.1 := by grind
    rw [e] at e4 ⊢
    rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl <;>
      exact pow4_zero (cancelL h4 (by grind))
  · have e : ζ.2 = -ζ.1 := by grind
    rw [e] at e4 ⊢
    have : ζ.1 = 0 := by
      rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl <;>
        exact pow4_zero (cancelL h4 (by grind))
    rw [this]; grind

/-! ## The coefficients of R₂ − m -/

theorem degLe_of_length {q : List F} {n : Nat} (h : q.length ≤ n + 1) : DegLe q n := fun k hk => by
  simp only [coeff, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : q.length ≤ k),
    Option.getD_none]

/-- R₂ − m after two forward steps along the line, read coefficient by coefficient: with
R₁ − m = A·t² + B·t + C and ζ = (uc, ud), its coefficients of t, t², t³, t⁴ are K1, K2, K3, K4. -/
theorem q2_coeffs (σ₁ σ₂ a₀ ua b₀ ub c₀ uc d₀ ud : F) :
    let h₂ := fwdP σ₁ ([a₀, ua], [b₀, ub]) ([c₀, uc], [d₀, ud])
    let h₃ := fwdP σ₂ ([c₀, uc], [d₀, ud]) h₂
    let A : F × F := (coeff (cs h₂.1) 2, coeff (cs h₂.2) 2)
    let B : F × F := (coeff (cs h₂.1) 1, coeff (cs h₂.2) 1)
    let C : F × F := (coeff (cs h₂.1) 0, coeff (cs h₂.2) 0)
    (coeff (cs h₃.1) 1 = (K1 σ₂ B C (uc, ud)).1 ∧ coeff (cs h₃.2) 1 = (K1 σ₂ B C (uc, ud)).2) ∧
    (coeff (cs h₃.1) 2 = (K2 σ₂ A B C).1 ∧ coeff (cs h₃.2) 2 = (K2 σ₂ A B C).2) ∧
    (coeff (cs h₃.1) 3 = (K3 σ₂ A B).1 ∧ coeff (cs h₃.2) 3 = (K3 σ₂ A B).2) ∧
    (coeff (cs h₃.1) 4 = (K4 σ₂ A).1 ∧ coeff (cs h₃.2) 4 = (K4 σ₂ A).2) := by
  intro h₂ h₃ A B C
  have hp4 : 4 < p := by have := Modulus.seven_le (p := p); omega
  obtain ⟨t2a, t2b⟩ := fwd_top σ₁ (l := ([a₀, ua], [b₀, ub])) (r := ([c₀, uc], [d₀, ud]))
    (z := (uc, ud)) (Nat.le_refl _) (top_cs (Nat.le_refl _) (top_lin c₀ uc))
    (top_cs (Nat.le_refl _) (top_lin d₀ ud)) (degLe_lin a₀ ua) (degLe_lin b₀ ub) (by omega)
  obtain ⟨t3a, t3b⟩ := fwd_top σ₂ (l := ([c₀, uc], [d₀, ud])) (r := h₂) (n := 2 * 1) (by omega)
    t2a t2b (degLe_lin c₀ uc) (degLe_lin d₀ ud) (by omega)
  have d1 : DegLe (cs h₂.1) 2 := t2a.deg
  have d2 : DegLe (cs h₂.2) 2 := t2b.deg
  have v1 : ∀ t, peval (cs h₂.1) t = C.1 + t * (B.1 + t * A.1) := fun t => peval_deg2 d1 t
  have v2 : ∀ t, peval (cs h₂.2) t = C.2 + t * (B.2 + t * A.2) := fun t => peval_deg2 d2 t
  have w1 : ∀ t, peval h₂.1 t = C.1 + t * (B.1 + t * A.1) + mid p := fun t => by
    have := v1 t; rw [peval_cs, ctr_def] at this; rw [← this]; grind
  have w2 : ∀ t, peval h₂.2 t = C.2 + t * (B.2 + t * A.2) + mid p := fun t => by
    have := v2 t; rw [peval_cs, ctr_def] at this; rw [← this]; grind
  let EU : List F := [c₀ + C.1 + (C.1 * C.1 - C.2 * C.2), (K1 σ₂ B C (uc, ud)).1, (K2 σ₂ A B C).1,
    (K3 σ₂ A B).1, (K4 σ₂ A).1]
  let EW : List F := [d₀ + C.2 + σ₂ * (2 * C.1 * C.2), (K1 σ₂ B C (uc, ud)).2, (K2 σ₂ A B C).2,
    (K3 σ₂ A B).2, (K4 σ₂ A).2]
  have eU : ∀ k, coeff (cs h₃.1) k = coeff EU k := coeff_eq_of_peval t3a.deg
    (degLe_of_length (by simp [EU])) hp4 (fun t => by
      have e1 := v1 t; have e2 := v2 t; have e3 := w1 t
      simp only [h₃, fwdP, peval_cs, ctr_def, peval_padd, peval_psub, peval_pmul, peval_lin] at e1 e2 ⊢
      rw [e1, e2, e3]
      simp only [EU, K1, K2, K3, K4, peval_cons, peval_nil]; grind)
  have eW : ∀ k, coeff (cs h₃.2) k = coeff EW k := coeff_eq_of_peval t3b.deg
    (degLe_of_length (by simp [EW])) hp4 (fun t => by
      have e1 := v1 t; have e2 := v2 t; have e3 := w2 t
      simp only [h₃, fwdP, peval_cs, ctr_def, peval_padd, peval_pmul, peval_pscale,
        peval_lin] at e1 e2 ⊢
      rw [e1, e2, e3]
      simp only [EW, K1, K2, K3, K4, peval_cons, peval_nil]; grind)
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> first | rw [eU]; rfl | rw [eW]; rfl

/-! ## Low degree of X or Y puts R₂ − m on a line -/

/-- If U² − W² has degree at most 4 while U + iW has degree exactly 4, then U − W or U + W is
constant. -/
theorem sq_diff_low (hp8 : 8 < p) {U W : List F} {x y : F} (hU : Top U 4 x) (hW : Top W 4 y)
    (hxy : x ≠ 0 ∨ y ≠ 0) (h : DegLe (psub (pmul U U) (pmul W W)) 4) :
    DegLe (psub U W) 0 ∨ DegLe (padd U W) 0 := by
  have prod : DegLe (pmul (psub U W) (padd U W)) 4 := by
    have hm : DegLe (pmul (psub U W) (padd U W)) 8 := (hU.deg.sub hW.deg).mul (hU.deg.add hW.deg)
    have hs : DegLe (psub (pmul U U) (pmul W W)) 8 := (hU.deg.mul hU.deg).sub (hW.deg.mul hW.deg)
    intro k hk
    rw [coeff_eq_of_peval hm hs hp8 (fun t => by
      simp only [peval_pmul, peval_psub, peval_padd]; grind) k]
    exact h k hk
  apply Classical.byContradiction
  intro hc
  have h1 : ¬DegLe (psub U W) 0 := fun h0 => hc (Or.inl h0)
  have h2 : ¬DegLe (padd U W) 0 := fun h0 => hc (Or.inr h0)
  obtain ⟨a, ha0, ha4, ea⟩ := exists_exact h1 4 (hU.deg.sub hW.deg)
  obtain ⟨b, hb0, hb4, eb⟩ := exists_exact h2 4 (hU.deg.add hW.deg)
  have hpm : x - y ≠ 0 ∨ x + y ≠ 0 := by
    apply Classical.byContradiction; intro hn
    have e1 : x - y = 0 := Classical.byContradiction fun h => hn (Or.inl h)
    have e2 : x + y = 0 := Classical.byContradiction fun h => hn (Or.inr h)
    have hx : x = 0 := cancelL two_ne (by grind)
    have hy : y = 0 := by grind
    rcases hxy with h | h <;> contradiction
  rcases hpm with h | h
  · have e4 : Exact (psub U W) 4 := ⟨hU.deg.sub hW.deg, by rw [coeff_psub, hU.top, hW.top]; exact h⟩
    have := exact_unique ea e4; subst this
    exact exact_not_degLe (Exact.mul e4 eb) (by omega) prod
  · have e4 : Exact (padd U W) 4 := ⟨hU.deg.add hW.deg, by rw [coeff_padd, hU.top, hW.top]; exact h⟩
    have := exact_unique eb e4; subst this
    exact exact_not_degLe (Exact.mul ea e4) (by omega) prod

/-- If 2σ·U·W has degree at most 4 while U + iW has degree exactly 4, then U or W is constant. -/
theorem prod_low {U W : List F} {x y σ : F} (hσ : σ = 1 ∨ σ = -1) (hU : Top U 4 x)
    (hW : Top W 4 y) (hxy : x ≠ 0 ∨ y ≠ 0) (h : DegLe (pmul (pscale (2 * σ) U) W) 4) :
    DegLe U 0 ∨ DegLe W 0 := by
  apply Classical.byContradiction
  intro hc
  have h1 : ¬DegLe U 0 := fun h0 => hc (Or.inl h0)
  have h2 : ¬DegLe W 0 := fun h0 => hc (Or.inr h0)
  obtain ⟨a, ha0, ha4, ea⟩ := exists_exact h1 4 hU.deg
  obtain ⟨b, hb0, hb4, eb⟩ := exists_exact h2 4 hW.deg
  rcases hxy with hx | hy
  · have := exact_unique ea (hU.exact hx); subst this
    exact exact_not_degLe (Exact.mul (ea.scale (two_sig_ne hσ)) eb) (by omega) h
  · have := exact_unique eb (hW.exact hy); subst this
    exact exact_not_degLe (Exact.mul (ea.scale (two_sig_ne hσ)) eb) (by omega) h

theorem sqs_norm {σ : F} (hσ : σ = 1 ∨ σ = -1) (z : F × F) :
    (sqs σ z).1 * (sqs σ z).1 + (sqs σ z).2 * (sqs σ z).2 =
      (z.1 * z.1 + z.2 * z.2) * (z.1 * z.1 + z.2 * z.2) := by
  simp only [sqs]; rcases hσ with rfl | rfl <;> grind

theorem mul_self_ne {x : F} (h : x ≠ 0) : x * x ≠ 0 := fun h0 => h (by
  rcases (Modulus.good (p := p)).dom _ _ h0 with h | h <;> exact h)

/-- **X and Y are large.**  Along a line whose d-direction is nonzero, for every choice of the
first three signs, both parts of R₃ − m have degree above 4. -/
theorem xy_big (hp8 : 8 < p) {σ₁ σ₂ σ₃ : F} (h₁ : σ₁ = 1 ∨ σ₁ = -1) (h₂ : σ₂ = 1 ∨ σ₂ = -1)
    (h₃ : σ₃ = 1 ∨ σ₃ = -1) {a₀ ua b₀ ub c₀ uc d₀ ud : F} (hud : ud ≠ 0) :
    ¬DegLe (cs (fwdP σ₃ (fwdP σ₁ ([a₀, ua], [b₀, ub]) ([c₀, uc], [d₀, ud]))
        (fwdP σ₂ ([c₀, uc], [d₀, ud]) (fwdP σ₁ ([a₀, ua], [b₀, ub]) ([c₀, uc], [d₀, ud])))).1) 4 ∧
      ¬DegLe (cs (fwdP σ₃ (fwdP σ₁ ([a₀, ua], [b₀, ub]) ([c₀, uc], [d₀, ud]))
        (fwdP σ₂ ([c₀, uc], [d₀, ud]) (fwdP σ₁ ([a₀, ua], [b₀, ub]) ([c₀, uc], [d₀, ud])))).2) 4 := by
  let H₂ := fwdP σ₁ ([a₀, ua], [b₀, ub]) ([c₀, uc], [d₀, ud])
  let H₃ := fwdP σ₂ ([c₀, uc], [d₀, ud]) H₂
  obtain ⟨t2a, t2b⟩ := fwd_top σ₁ (l := ([a₀, ua], [b₀, ub])) (r := ([c₀, uc], [d₀, ud]))
    (z := (uc, ud)) (Nat.le_refl _) (top_cs (Nat.le_refl _) (top_lin c₀ uc))
    (top_cs (Nat.le_refl _) (top_lin d₀ ud)) (degLe_lin a₀ ua) (degLe_lin b₀ ub) (by omega)
  obtain ⟨t3a, t3b⟩ := fwd_top σ₂ (l := ([c₀, uc], [d₀, ud])) (r := H₂) (n := 2 * 1) (by omega)
    t2a t2b (degLe_lin c₀ uc) (degLe_lin d₀ ud) (by omega)
  have hq := q2_coeffs σ₁ σ₂ a₀ ua b₀ ub c₀ uc d₀ ud
  simp only [] at hq
  obtain ⟨⟨k1a, k1b⟩, ⟨k2a, k2b⟩, ⟨k3a, k3b⟩, ⟨k4a, k4b⟩⟩ := hq
  have eA : ((coeff (cs H₂.1) 2, coeff (cs H₂.2) 2) : F × F) = sqs σ₁ (uc, ud) := by
    have a1 := t2a.top; have a2 := t2b.top
    exact Prod.ext a1 a2
  have hζ : uc * uc + ud * ud ≠ 0 := sumsq_ne (Or.inr hud)
  have hA : (sqs σ₁ (uc, ud)).1 * (sqs σ₁ (uc, ud)).1 + (sqs σ₁ (uc, ud)).2 * (sqs σ₁ (uc, ud)).2
      ≠ 0 := by rw [sqs_norm h₁]; exact mul_self_ne hζ
  have hA2 : (sqs σ₂ (sqs σ₁ (uc, ud))).1 ≠ 0 ∨ (sqs σ₂ (sqs σ₁ (uc, ud))).2 ≠ 0 :=
    ne_zero_of_sumsq (by rw [sqs_norm h₂]; exact mul_self_ne hA)
  have finish : ∀ ω : F × F, (ω = (0, 1) ∨ ω = (1, 0) ∨ ω = (1, 1) ∨ ω = (1, -1)) →
      (∀ k, 1 ≤ k → k ≤ 4 → cross ω (coeff (cs H₃.1) k, coeff (cs H₃.2) k) = 0) → False := by
    intro ω hω hk
    have hωnz : ω.1 ≠ 0 ∨ ω.2 ≠ 0 := by
      have h1 := Modulus.one_ne_zero (p := p)
      rcases hω with rfl | rfl | rfl | rfl
      · exact Or.inr h1
      · exact Or.inl h1
      · exact Or.inl h1
      · exact Or.inl h1
    have e1 := hk 1 (by omega) (by omega)
    have e2 := hk 2 (by omega) (by omega)
    have e3 := hk 3 (by omega) (by omega)
    have e4 := hk 4 (by omega) (by omega)
    rw [k1a, k1b] at e1; rw [k2a, k2b] at e2; rw [k3a, k3b] at e3; rw [k4a, k4b] at e4
    rw [eA] at e2 e3 e4
    have hc := para_chain h₂ hA hωnz e4 e3 e2 e1
    exact hud (para_zeta h₁ h₂ hω e4 hc)
  constructor
  · intro hX
    have hUW : DegLe (psub (pmul (cs H₃.1) (cs H₃.1)) (pmul (cs H₃.2) (cs H₃.2))) 4 :=
      degLe_of_padd (DegLe.of_sub_const hX)
        (((DegLe.of_sub_const t2a.deg).mono (by omega)).add (DegLe.of_sub_const t3a.deg))
    rcases sq_diff_low hp8 t3a t3b hA2 hUW with h | h
    · exact finish (1, 1) (by simp) (fun k hk1 _ => by
        have := h k (by omega); rw [coeff_psub] at this; simp only [cross]; grind)
    · exact finish (1, -1) (by simp) (fun k hk1 _ => by
        have := h k (by omega); rw [coeff_padd] at this; simp only [cross]; grind)
  · intro hY
    have hUW : DegLe (pmul (pscale (2 * σ₃) (cs H₃.1)) (cs H₃.2)) 4 :=
      degLe_of_padd (DegLe.of_sub_const hY)
        (((DegLe.of_sub_const t2b.deg).mono (by omega)).add (DegLe.of_sub_const t3b.deg))
    rcases prod_low h₃ t3a t3b hA2 hUW with h | h
    · exact finish (0, 1) (by simp) (fun k hk1 _ => by
        have := h k (by omega); simp only [cross]; grind)
    · exact finish (1, 0) (by simp) (fun k hk1 _ => by
        have := h k (by omega); simp only [cross]; grind)

/-! ## Exact degrees of a′ and c′ − 143·a′ from the degrees of X and Y -/

/-- If X = Re(R₃ − m) and Y = Im(R₃ − m) have exact degrees r, d ≤ n with 2n < r + 2d, and
R₂ has degree at most n, then a′ has exact degree 2(r + d) and c′ − 143·a′ exact degree r + 2d. -/
theorem ag_exact_var {H L : List F × List F} {σ₄ σ₅ : F} (hσ₄ : σ₄ = 1 ∨ σ₄ = -1)
    (hσ₅ : σ₅ = 1 ∨ σ₅ = -1) {n h r d : Nat} (hX : Exact (cs L.1) r) (hY : Exact (cs L.2) d)
    (hrn : r ≤ n) (hdn : d ≤ n) (hrd : 2 * n < r + 2 * d) (hH1 : DegLe H.1 h) (hH2 : DegLe H.2 h)
    (hh : h ≤ n) :
    Exact (apP L (fwdP σ₄ H L)) (2 * (r + d)) ∧ Exact (gP σ₅ L (fwdP σ₄ H L)) (r + 2 * d) := by
  have dL1 : DegLe L.1 n := (DegLe.of_sub_const hX.deg).mono hrn
  have dL2 : DegLe L.2 n := (DegLe.of_sub_const hY.deg).mono hdn
  have dX : DegLe (cs L.1) n := hX.deg.mono hrn
  have dY : DegLe (cs L.2) n := hY.deg.mono hdn
  -- R₄ = fwdP σ₄ H L
  have XY : Exact (pmul (pscale (2 * σ₄) (cs L.1)) (cs L.2)) (r + d) :=
    Exact.mul (hX.scale (two_sig_ne hσ₄)) hY
  have R2 : Exact (fwdP σ₄ H L).2 (r + d) :=
    Exact.low_add ((hH2.mono hh).add dL2) XY (by omega)
  have cR2 : Exact (cs (fwdP σ₄ H L).2) (r + d) := Exact.sub_const _ (by omega) R2
  have R1 : DegLe (fwdP σ₄ H L).1 (2 * n) := by
    have e : 2 * n = n + n := by omega
    rw [e]
    exact (((hH1.mono hh).add dL1).mono (by omega)).add ((dX.mul dX).sub (dY.mul dY))
  refine ⟨?_, ?_⟩
  · have RR : Exact (pmul (cs (fwdP σ₄ H L).2) (cs (fwdP σ₄ H L).2)) (2 * (r + d)) := by
      have := Exact.mul cR2 cR2; rwa [show r + d + (r + d) = 2 * (r + d) by omega] at this
    have YY : DegLe (pmul (cs L.2) (cs L.2)) (2 * n) := by
      have := dY.mul dY; rwa [show n + n = 2 * n by omega] at this
    have inner : Exact (padd (psub (pmul (cs L.2) (cs L.2))
        (pmul (cs (fwdP σ₄ H L).2) (cs (fwdP σ₄ H L).2))) L.2) (2 * (r + d)) :=
      Exact.add_low (Exact.low_sub YY RR (by omega)) dL2 (by omega)
    exact Exact.low_add (dL1.mono (by omega) |>.add (R1.scale _)) inner (by omega)
  · have prod : Exact (pmul (pscale (2 * σ₅) (cs L.2)) (cs (fwdP σ₄ H L).2)) (r + 2 * d) := by
      have := Exact.mul (hY.scale (two_sig_ne hσ₅)) cR2
      rwa [show d + (r + d) = r + 2 * d by omega] at this
    exact Exact.low_add R1 (Exact.add_low prod R2.deg (by omega)) (by omega)

/-! ## Lines whose d-direction is nonzero -/

/-- **Every sign pattern separates** along a line whose d-direction is nonzero: the polynomial
ν·a′ + μ·(c′ − 143·a′) − e has an exact degree between 1 and 32. -/
theorem lineQ_exact_dmove (hp8 : 8 < p) {x₀ u : St p} (hud : u.d ≠ 0) {ν μ e : F}
    (hνμ : ¬(ν = 0 ∧ μ = 0)) {σ₁ σ₂ σ₃ σ₄ σ₅ : F} (h₁ : σ₁ = 1 ∨ σ₁ = -1)
    (h₂ : σ₂ = 1 ∨ σ₂ = -1) (h₃ : σ₃ = 1 ∨ σ₃ = -1) (h₄ : σ₄ = 1 ∨ σ₄ = -1)
    (h₅ : σ₅ = 1 ∨ σ₅ = -1) :
    ∃ d, d ≤ 32 ∧ Exact (lineQ ν μ e x₀ u σ₁ σ₂ σ₃ σ₄ σ₅) d := by
  obtain ⟨nX, nY⟩ := xy_big hp8 h₁ h₂ h₃ (a₀ := x₀.a) (ua := u.a) (b₀ := x₀.b) (ub := u.b)
    (c₀ := x₀.c) (uc := u.c) (d₀ := x₀.d) hud
  obtain ⟨t3a, t3b, -, -⟩ := fwd4_topA σ₁ σ₂ σ₃ σ₄ x₀.a u.a x₀.b u.b x₀.c u.c x₀.d u.d
  obtain ⟨r, hr4, hr8, eX⟩ := exists_exact nX 8 t3a.deg
  obtain ⟨d, hd4, hd8, eY⟩ := exists_exact nY 8 t3b.deg
  have hζ : u.c * u.c + u.d * u.d ≠ 0 := sumsq_ne (Or.inr hud)
  have hA3 : (sqs σ₃ (sqs σ₂ (sqs σ₁ (u.c, u.d)))).1 ≠ 0 ∨
      (sqs σ₃ (sqs σ₂ (sqs σ₁ (u.c, u.d)))).2 ≠ 0 :=
    ne_zero_of_sumsq (by
      rw [sqs_norm h₃, sqs_norm h₂, sqs_norm h₁]
      exact mul_self_ne (mul_self_ne (mul_self_ne hζ)))
  have h8 : r = 8 ∨ d = 8 := by
    rcases hA3 with h | h
    · exact Or.inl (exact_unique eX (t3a.exact h))
    · exact Or.inr (exact_unique eY (t3b.exact h))
  -- R₂ = h₃ has degree at most 4
  obtain ⟨t2a, t2b⟩ := fwd_top σ₁ (l := lh0 x₀ u) (r := lh1 x₀ u) (z := (u.c, u.d))
    (Nat.le_refl _) (top_cs (Nat.le_refl _) (top_lin x₀.c u.c))
    (top_cs (Nat.le_refl _) (top_lin x₀.d u.d)) (degLe_lin x₀.a u.a) (degLe_lin x₀.b u.b) (by omega)
  obtain ⟨t3a', t3b'⟩ := fwd_top σ₂ (l := lh1 x₀ u) (r := fwdP σ₁ (lh0 x₀ u) (lh1 x₀ u))
    (n := 2 * 1) (by omega) t2a t2b (degLe_lin x₀.c u.c) (degLe_lin x₀.d u.d) (by omega)
  obtain ⟨ea, eg⟩ := ag_exact_var (n := 8) (h := 4) h₄ h₅ eX eY hr8 hd8 (by omega)
    (DegLe.of_sub_const t3a'.deg) (DegLe.of_sub_const t3b'.deg) (by omega)
  obtain ⟨k, hk1, hk2, hq⟩ := lin2_exact ea eg (by omega) (by omega) hνμ (e := e)
  exact ⟨k, by omega, hq⟩

/-- The product over the 32 sign patterns: if every pattern separates, no nonzero
ν·a′ + μ·(c′ − 143·a′) is constant along the line, once p > 1024. -/
theorem line_core_of (hp : 1024 < p) (K : Key p) {x₀ u : St p} {ν μ e : F}
    (hQ : ∀ σ₁ σ₂ σ₃ σ₄ σ₅ : F, (σ₁ = 1 ∨ σ₁ = -1) → (σ₂ = 1 ∨ σ₂ = -1) → (σ₃ = 1 ∨ σ₃ = -1) →
      (σ₄ = 1 ∨ σ₄ = -1) → (σ₅ = 1 ∨ σ₅ = -1) →
      ∃ d, d ≤ 32 ∧ Exact (lineQ ν μ e x₀ u σ₁ σ₂ σ₃ σ₄ σ₅) d)
    (h : ∀ t, ν * (crossMix K (feistel4 (ln x₀ u t))).a +
      μ * ((crossMix K (feistel4 (ln x₀ u t))).c - (crossMix K (feistel4 (ln x₀ u t))).a * 143) =
        e) : False := by
  let T := both (fun σ₁ => both (fun σ₂ => both (fun σ₃ => both (fun σ₄ =>
    both (fun σ₅ => lineQ ν μ e x₀ u σ₁ σ₂ σ₃ σ₄ σ₅)))))
  obtain ⟨D, hD, hT⟩ : ∃ D, D ≤ 2 * (2 * (2 * (2 * (2 * 32)))) ∧ Exact T D :=
    Exact.both (fun σ₁ h₁ => Exact.both (fun σ₂ h₂ => Exact.both (fun σ₃ h₃ =>
      Exact.both (fun σ₄ h₄ => Exact.both (fun σ₅ h₅ => hQ σ₁ σ₂ σ₃ σ₄ σ₅ h₁ h₂ h₃ h₄ h₅)))))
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

/-- From a round mapping a line into a line to the XOR-free core: some nonzero
ν·a′ + μ·(c′ − 143·a′) is constant along the line after the SL(2) step. -/
theorem round_line_core {K : Key p} (hK : K.Lin) {x₀ u w₀ w₁ : St p}
    (h : ∀ t, ∃ s, round K (ln x₀ u t) = ln w₀ w₁ s) :
    ∃ ν μ e : F, ¬(ν = 0 ∧ μ = 0) ∧ ∀ t,
      ν * (crossMix K (feistel4 (ln (sl2Step K.M x₀) (sl2Step K.M u) t))).a +
        μ * ((crossMix K (feistel4 (ln (sl2Step K.M x₀) (sl2Step K.M u) t))).c -
          (crossMix K (feistel4 (ln (sl2Step K.M x₀) (sl2Step K.M u) t))).a * 143) = e := by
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
  · refine ⟨1, 0, w₀.a * K.rd, fun h0 => Modulus.one_ne_zero (p := p) h0.1, fun t => ?_⟩
    obtain ⟨s, ha, -⟩ := key t
    rw [ha, hw.1]; grind
  · refine ⟨w₁.c + 143 * -(w₁.a * K.rd), -(w₁.a * K.rd), w₁.c * (w₀.a * K.rd) - w₁.a * K.rd * w₀.c,
      fun ⟨h1, h2⟩ => hw ⟨by grind, by grind⟩, fun t => ?_⟩
    obtain ⟨s, ha, hc⟩ := key t
    rw [ha, hc]; grind

/-- **Theorem K, lines with a moving d.**  For every prime p ≡ 3 (mod 4) above 1024 and every
key with `Key.Lin`: no round maps a line into a line when, after the SL(2) step, d moves along
it.  The XOR steps are not used. -/
theorem round_no_line_dmove (hp : 1024 < p) {K : Key p} (hK : K.Lin) {x₀ u w₀ w₁ : St p}
    (hu : (sl2Step K.M u).d ≠ 0) (h : ∀ t, ∃ s, round K (ln x₀ u t) = ln w₀ w₁ s) : False := by
  obtain ⟨ν, μ, e, hνμ, hc⟩ := round_line_core hK h
  exact line_core_of hp K (fun σ₁ σ₂ σ₃ σ₄ σ₅ h₁ h₂ h₃ h₄ h₅ =>
    lineQ_exact_dmove (by omega) hu hνμ h₁ h₂ h₃ h₄ h₅) hc

/-! ## The horizontal direction: d fixed, c moving -/

/-- **A real-dominant forward step.**  If Re(R − m) has exact degree a with top x and
Im(R − m) exact degree b < a with top y, and L has degree c below both 2a and a + b, then the
new R − m has Re of degree 2a (top x²) and Im of degree a + b (top 2σxy). -/
theorem fwd_rd (σ : F) {l r : List F × List F} {a b c : Nat} {x y : F} (ha : 1 ≤ a)
    (hP : Top (cs r.1) a x) (hQ : Top (cs r.2) b y) (hba : b < a) (hl1 : DegLe l.1 c)
    (hl2 : DegLe l.2 c) (hc2 : c < a + b) :
    Top (cs (fwdP σ l r).1) (2 * a) (x * x) ∧ Top (cs (fwdP σ l r).2) (a + b) (2 * σ * x * y) := by
  have r1 : DegLe r.1 a := DegLe.of_sub_const hP.deg
  have r2 : DegLe r.2 b := DegLe.of_sub_const hQ.deg
  have PP : Top (pmul (cs r.1) (cs r.1)) (2 * a) (x * x) := by
    have := top_pmul hP hP; rwa [show a + a = 2 * a by omega] at this
  have QQ : Top (pmul (cs r.2) (cs r.2)) (2 * a) 0 :=
    ⟨(hQ.deg.mul hQ.deg).mono (by omega), (hQ.deg.mul hQ.deg) (2 * a) (by omega)⟩
  have G1 : Top (psub (pmul (cs r.1) (cs r.1)) (pmul (cs r.2) (cs r.2))) (2 * a) (x * x) := by
    have := top_psub PP QQ; rwa [show x * x - 0 = x * x by grind] at this
  have G2 : Top (pmul (pscale (2 * σ) (cs r.1)) (cs r.2)) (a + b) (2 * σ * x * y) := by
    have := top_pmul (top_pscale (2 * σ) hP) hQ; rwa [show 2 * σ * x * y = 2 * σ * x * y from rfl]
  have L1 : DegLe (padd l.1 r.1) (2 * a - 1) :=
    (DegLe.mono hl1 (m := 2 * a - 1) (by omega)).add (DegLe.mono r1 (m := 2 * a - 1) (by omega))
  have L2 : DegLe (padd l.2 r.2) (a + b - 1) :=
    (DegLe.mono hl2 (m := a + b - 1) (by omega)).add (DegLe.mono r2 (m := a + b - 1) (by omega))
  exact ⟨top_cs (by omega) (top_low_add L1 G1 (by omega)),
    top_cs (by omega) (top_low_add L2 G2 (by omega))⟩

/-- Along a horizontal line, Im(R₁ − m) is γ + β·t with β = ub + 2σ·uc·(d₀ − m). -/
theorem horiz_im1 (σ₁ a₀ ua b₀ ub c₀ uc d₀ : F) :
    ∀ k, coeff (cs (fwdP σ₁ ([a₀, ua], [b₀, ub]) ([c₀, uc], [d₀, 0])).2) k =
      coeff [b₀ + d₀ - mid p + 2 * σ₁ * (c₀ - mid p) * (d₀ - mid p),
        ub + 2 * σ₁ * uc * (d₀ - mid p)] k := by
  have hp2 : 2 < p := by have := Modulus.seven_le (p := p); omega
  have hd : DegLe (cs (fwdP σ₁ ([a₀, ua], [b₀, ub]) ([c₀, uc], [d₀, 0])).2) 2 :=
    (fwd_top σ₁ (l := ([a₀, ua], [b₀, ub])) (r := ([c₀, uc], [d₀, 0])) (z := (uc, 0))
      (Nat.le_refl _) (top_cs (Nat.le_refl _) (top_lin c₀ uc)) (top_cs (Nat.le_refl _) (top_lin d₀ 0))
      (degLe_lin a₀ ua) (degLe_lin b₀ ub) (by omega)).2.deg
  exact coeff_eq_of_peval hd ((degLe_lin _ _).mono (by omega)) hp2 (fun t => by
    simp only [fwdP, peval_cs, ctr_def, peval_padd, peval_pmul, peval_pscale, peval_lin]
    grind)

/-- **A good horizontal pattern.**  If Im(R₁ − m) is not identically 0, then X = Re(R₃ − m) has
exact degree 8 and Y = Im(R₃ − m) exact degree 6 or 7, and the pattern separates. -/
theorem lineQ_exact_horiz {x₀ u : St p} (hud : u.d = 0) (huc : u.c ≠ 0)
    {ν μ e : F} (hνμ : ¬(ν = 0 ∧ μ = 0)) {σ₁ σ₂ σ₃ σ₄ σ₅ : F}
    (h₄ : σ₄ = 1 ∨ σ₄ = -1) (h₅ : σ₅ = 1 ∨ σ₅ = -1)
    (hgood : u.b + 2 * σ₁ * u.c * (x₀.d - mid p) ≠ 0 ∨
      x₀.b + x₀.d - mid p + 2 * σ₁ * (x₀.c - mid p) * (x₀.d - mid p) ≠ 0)
    (h₂ : σ₂ = 1 ∨ σ₂ = -1) (h₃ : σ₃ = 1 ∨ σ₃ = -1) :
    ∃ d, d ≤ 32 ∧ Exact (lineQ ν μ e x₀ u σ₁ σ₂ σ₃ σ₄ σ₅) d := by
  have hl1 : lh1 x₀ u = ([x₀.c, u.c], [x₀.d, 0]) := by simp only [lh1, hud]
  let β := u.b + 2 * σ₁ * u.c * (x₀.d - mid p)
  let γ := x₀.b + x₀.d - mid p + 2 * σ₁ * (x₀.c - mid p) * (x₀.d - mid p)
  let H₂ := fwdP σ₁ (lh0 x₀ u) ([x₀.c, u.c], [x₀.d, 0])
  let H₃ := fwdP σ₂ ([x₀.c, u.c], [x₀.d, 0]) H₂
  have him : ∀ k, coeff (cs H₂.2) k = coeff [γ, β] k := horiz_im1 σ₁ x₀.a u.a x₀.b u.b x₀.c u.c x₀.d
  -- Re(R₁ − m): degree 2, top uc²
  obtain ⟨t2a, -⟩ := fwd_top σ₁ (l := lh0 x₀ u) (r := ([x₀.c, u.c], [x₀.d, 0])) (z := (u.c, 0))
    (Nat.le_refl _) (top_cs (Nat.le_refl _) (top_lin x₀.c u.c))
    (top_cs (Nat.le_refl _) (top_lin x₀.d 0)) (degLe_lin x₀.a u.a) (degLe_lin x₀.b u.b) (by omega)
  have T1a : Top (cs H₂.1) 2 (u.c * u.c) := by
    have := t2a; simp only [sqs] at this; rwa [show u.c * u.c - 0 * 0 = u.c * u.c by grind] at this
  have huc2 : u.c * u.c ≠ 0 := mul_self_ne huc
  -- Im(R₁ − m): exact degree b ∈ {0, 1}
  obtain ⟨b, y₁, hb, hy₁, T1b⟩ : ∃ b y₁, b ≤ 1 ∧ y₁ ≠ 0 ∧ Top (cs H₂.2) b y₁ := by
    by_cases hβ : β = 0
    · have hγ : γ ≠ 0 := by rcases hgood with h | h; exact absurd hβ h; exact h
      refine ⟨0, γ, by omega, hγ, fun k hk => ?_, ?_⟩
      · rw [him]; cases k with
        | zero => omega
        | succ k => cases k with
          | zero => simp only [coeff_cons_succ, coeff_cons_zero]; exact hβ
          | succ k => simp only [coeff_cons_succ, coeff_nil]
      · rw [him]; simp only [coeff_cons_zero]
    · refine ⟨1, β, Nat.le_refl _, hβ, fun k hk => ?_, ?_⟩
      · rw [him]; cases k with
        | zero => omega
        | succ k => cases k with
          | zero => omega
          | succ k => simp only [coeff_cons_succ, coeff_nil]
      · rw [him]; simp only [coeff_cons_succ, coeff_cons_zero]
  -- two real-dominant steps
  obtain ⟨T2a, T2b⟩ := fwd_rd σ₂ (l := ([x₀.c, u.c], [x₀.d, 0])) (r := H₂) (c := 1) (by omega)
    T1a T1b (by omega) (degLe_lin _ _) (degLe_lin _ _) (by omega)
  obtain ⟨T3a, T3b⟩ := fwd_rd σ₃ (l := H₂) (r := H₃) (c := 2) (by omega) T2a T2b (by omega)
    (DegLe.of_sub_const T1a.deg) (DegLe.of_sub_const ((DegLe.mono T1b.deg (by omega) :
      DegLe (cs H₂.2) 2))) (by omega)
  have x8 : u.c * u.c * (u.c * u.c) * (u.c * u.c * (u.c * u.c)) ≠ 0 :=
    mul_self_ne (mul_self_ne huc2)
  have y8 : 2 * σ₃ * (u.c * u.c * (u.c * u.c)) * (2 * σ₂ * (u.c * u.c) * y₁) ≠ 0 := by
    intro h0
    have a1 := two_sig_ne h₃; have a2 := two_sig_ne h₂; have a3 := mul_self_ne huc2
    exact Modulus.mul_ne (Modulus.mul_ne a1 a3) (Modulus.mul_ne (Modulus.mul_ne a2 huc2) hy₁) h0
  obtain ⟨ea, eg⟩ := ag_exact_var (L := fwdP σ₃ H₂ H₃) (H := H₃) (n := 8) (h := 4) h₄ h₅
    (T3a.exact x8) (T3b.exact y8) (by omega) (by omega) (by omega)
    (DegLe.of_sub_const T2a.deg) ((DegLe.of_sub_const T2b.deg).mono (by omega)) (by omega)
  obtain ⟨k, hk1, hk2, hq⟩ := lin2_exact ea eg (by omega) (by omega) hνμ (e := e)
  refine ⟨k, by omega, ?_⟩
  unfold lineQ fwd4; rw [hl1]; exact hq

theorem top_add {q r : List F} {n : Nat} {x y : F} (hq : Top q n x) (hr : Top r n y) :
    Top (padd q r) n (x + y) :=
  ⟨hq.deg.add hr.deg, by rw [coeff_padd, hq.top, hr.top]⟩

/-- The tie: Y of degree n/2.  Then the tops of Re(R₄ − m)·1 and of 2σ·Y·Im(R₄ − m) meet at degree
2n, and c′ − 143·a′ keeps degree 2n when their sum x² + 4σ₄σ₅·x·y² is nonzero. -/
theorem ag_exact_tie {H L : List F × List F} {σ₄ σ₅ : F} (hσ₄ : σ₄ = 1 ∨ σ₄ = -1)
    {n d h : Nat} {x y : F} (hX : Top (cs L.1) n x) (hx : x ≠ 0)
    (hY : Top (cs L.2) d y) (hy : y ≠ 0) (hdn : 2 * d = n) (hd : 1 ≤ d) (hH1 : DegLe H.1 h)
    (hH2 : DegLe H.2 h) (hh : h ≤ n) (htop : x * x + 2 * σ₅ * y * (2 * σ₄ * x * y) ≠ 0) :
    Exact (apP L (fwdP σ₄ H L)) (2 * (n + d)) ∧ Exact (gP σ₅ L (fwdP σ₄ H L)) (2 * n) := by
  have dL1 : DegLe L.1 n := DegLe.of_sub_const hX.deg
  have dL2 : DegLe L.2 n := (DegLe.of_sub_const hY.deg).mono (by omega)
  have dY : DegLe (cs L.2) n := hY.deg.mono (by omega)
  have XY : Top (pmul (pscale (2 * σ₄) (cs L.1)) (cs L.2)) (n + d) (2 * σ₄ * x * y) :=
    top_pmul (top_pscale (2 * σ₄) hX) hY
  have xy0 : 2 * σ₄ * x * y ≠ 0 := Modulus.mul_ne (Modulus.mul_ne (two_sig_ne hσ₄) hx) hy
  have R2 : Top (fwdP σ₄ H L).2 (n + d) (2 * σ₄ * x * y) :=
    top_low_add ((hH2.mono hh).add dL2) XY (by omega)
  have cR2 : Top (cs (fwdP σ₄ H L).2) (n + d) (2 * σ₄ * x * y) := top_cs (by omega) R2
  have XX : Top (pmul (cs L.1) (cs L.1)) (2 * n) (x * x) := by
    have := top_pmul hX hX; rwa [show n + n = 2 * n by omega] at this
  have YY : Top (pmul (cs L.2) (cs L.2)) (2 * n) 0 :=
    ⟨(hY.deg.mul hY.deg).mono (by omega), (hY.deg.mul hY.deg) (2 * n) (by omega)⟩
  have R1 : Top (fwdP σ₄ H L).1 (2 * n) (x * x) := by
    have := top_psub XX YY; rw [show x * x - 0 = x * x by grind] at this
    exact top_low_add (((hH1.mono hh).add dL1).mono (Nat.le_refl _)) this (by omega)
  refine ⟨?_, ?_⟩
  · have RR : Exact (pmul (cs (fwdP σ₄ H L).2) (cs (fwdP σ₄ H L).2)) (2 * (n + d)) := by
      have := Exact.mul (cR2.exact xy0) (cR2.exact xy0)
      rwa [show n + d + (n + d) = 2 * (n + d) by omega] at this
    have YY' : DegLe (pmul (cs L.2) (cs L.2)) (2 * n) := YY.deg
    have inner : Exact (padd (psub (pmul (cs L.2) (cs L.2))
        (pmul (cs (fwdP σ₄ H L).2) (cs (fwdP σ₄ H L).2))) L.2) (2 * (n + d)) :=
      Exact.add_low (Exact.low_sub YY' RR (by omega)) dL2 (by omega)
    exact Exact.low_add (dL1.mono (by omega) |>.add (R1.deg.scale _)) inner (by omega)
  · have prod : Top (pmul (pscale (2 * σ₅) (cs L.2)) (cs (fwdP σ₄ H L).2)) (2 * n)
        (2 * σ₅ * y * (2 * σ₄ * x * y)) := by
      have := top_pmul (top_pscale (2 * σ₅) hY) cR2
      rwa [show d + (n + d) = 2 * n by omega] at this
    have g := top_add R1 (top_add_low prod R2.deg (by omega))
    rw [show x * x + 2 * σ₅ * y * (2 * σ₄ * x * y) = x * x + 2 * σ₅ * y * (2 * σ₄ * x * y) from rfl]
      at htop
    exact g.exact htop

theorem five_ne : (5 : F) ≠ 0 := by
  intro h; have h1 := congrArg Fin.val h
  have : (5 : F).val = 5 := by
    show 5 % p = 5; exact Nat.mod_eq_of_lt (by have := Modulus.seven_le (p := p); omega)
  rw [this] at h1; exact absurd h1 (by show 5 ≠ 0 % p; rw [Nat.zero_mod]; omega)

theorem tie_five : (1 : F) + 4 * 1 * 1 = 5 := by grind
theorem tie_three1 : (1 : F) + 4 * 1 * -1 = -3 := by grind
theorem tie_three2 : (1 : F) + 4 * -1 * 1 = -3 := by grind
theorem tie_five2 : (1 : F) + 4 * -1 * -1 = 5 := by grind
theorem eq_zero_of_neg {x : F} (h : -x = 0) : x = 0 := by grind

/-- **The horizontal tie.**  On the horizontal line with d = m, b = 0 and no b-direction,
Im(R₁ − m) vanishes, Im(R₂ − m) is the constant m, and Y has degree 4: every sign pattern still
separates, because 1 + 4σ₄σ₅ is 5 or −3. -/
theorem lineQ_exact_horiz_tie {x₀ u : St p} (hud : u.d = 0) (huc : u.c ≠ 0)
    (hd0 : x₀.d = mid p) (hb0 : x₀.b = 0) (hub : u.b = 0) {ν μ e : F} (hνμ : ¬(ν = 0 ∧ μ = 0))
    {σ₁ σ₂ σ₃ σ₄ σ₅ : F} (h₃ : σ₃ = 1 ∨ σ₃ = -1) (h₄ : σ₄ = 1 ∨ σ₄ = -1)
    (h₅ : σ₅ = 1 ∨ σ₅ = -1) :
    ∃ d, d ≤ 32 ∧ Exact (lineQ ν μ e x₀ u σ₁ σ₂ σ₃ σ₄ σ₅) d := by
  have hp4 : 4 < p := by have := Modulus.seven_le (p := p); omega
  have hl1 : lh1 x₀ u = ([x₀.c, u.c], [x₀.d, 0]) := by simp only [lh1, hud]
  let H₂ := fwdP σ₁ (lh0 x₀ u) ([x₀.c, u.c], [x₀.d, 0])
  let H₃ := fwdP σ₂ ([x₀.c, u.c], [x₀.d, 0]) H₂
  have him : ∀ k, coeff (cs H₂.2) k = coeff [x₀.b + x₀.d - mid p +
      2 * σ₁ * (x₀.c - mid p) * (x₀.d - mid p), u.b + 2 * σ₁ * u.c * (x₀.d - mid p)] k :=
    horiz_im1 σ₁ x₀.a u.a x₀.b u.b x₀.c u.c x₀.d
  have hz1 : ∀ k, coeff (cs H₂.2) k = 0 := by
    intro k; rw [him, hb0, hub, hd0]
    cases k with
    | zero => simp only [coeff_cons_zero]; grind
    | succ k => cases k with
      | zero => simp only [coeff_cons_succ, coeff_cons_zero]; grind
      | succ k => simp only [coeff_cons_succ, coeff_nil]
  obtain ⟨t2a, -⟩ := fwd_top σ₁ (l := lh0 x₀ u) (r := ([x₀.c, u.c], [x₀.d, 0])) (z := (u.c, 0))
    (Nat.le_refl _) (top_cs (Nat.le_refl _) (top_lin x₀.c u.c))
    (top_cs (Nat.le_refl _) (top_lin x₀.d 0)) (degLe_lin x₀.a u.a) (degLe_lin x₀.b u.b) (by omega)
  have T1a : Top (cs H₂.1) 2 (u.c * u.c) := by
    have := t2a; simp only [sqs] at this; rwa [show u.c * u.c - 0 * 0 = u.c * u.c by grind] at this
  have T1b : Top (cs H₂.2) 0 0 := ⟨fun k _ => hz1 k, hz1 0⟩
  obtain ⟨T2a, -⟩ := fwd_rd σ₂ (l := ([x₀.c, u.c], [x₀.d, 0])) (r := H₂) (c := 1) (by omega)
    T1a T1b (by omega) (degLe_lin _ _) (degLe_lin _ _) (by omega)
  -- Im(R₂ − m) is the constant m
  have T2b : Top (cs H₃.2) 0 (mid p) := by
    have hv : ∀ t, peval (cs H₂.2) t = 0 := peval_allzero _ hz1
    have hc := coeff_eq_of_peval (P := cs H₃.2) (Q := [mid p]) (n := 4)
      ((fwd_top σ₂ (l := ([x₀.c, u.c], [x₀.d, 0])) (r := H₂) (n := 2 * 1) (z := (u.c * u.c, 0))
        (by omega) T1a ⟨T1b.deg.mono (by omega), hz1 2⟩ (degLe_lin _ _) (degLe_lin _ _)
        (by omega)).2.deg)
      (degLe_of_length (by simp)) hp4 (fun t => by
        have e1 := hv t
        simp only [H₃, fwdP, peval_cs, ctr_def, peval_padd, peval_pmul, peval_pscale,
          peval_cons, peval_nil] at e1 ⊢
        rw [hd0]; grind)
    exact ⟨fun k hk => by rw [hc]; cases k with
      | zero => omega
      | succ k => simp only [coeff_cons_succ, coeff_nil],
      by rw [hc]; simp only [coeff_cons_zero]⟩
  obtain ⟨T3a, T3b⟩ := fwd_rd σ₃ (l := H₂) (r := H₃) (c := 2) (by omega) T2a T2b (by omega)
    (DegLe.of_sub_const T1a.deg) (DegLe.of_sub_const (T1b.deg.mono (by omega) :
      DegLe (cs H₂.2) 2)) (by omega)
  have huc2 : u.c * u.c ≠ 0 := mul_self_ne huc
  have hm : mid p ≠ 0 := by
    intro h0; have := two_mid (p := p); rw [h0] at this
    exact Modulus.one_ne_zero (p := p) (by grind)
  have x8 : u.c * u.c * (u.c * u.c) * (u.c * u.c * (u.c * u.c)) ≠ 0 :=
    mul_self_ne (mul_self_ne huc2)
  have y4 : 2 * σ₃ * (u.c * u.c * (u.c * u.c)) * mid p ≠ 0 :=
    Modulus.mul_ne (Modulus.mul_ne (two_sig_ne h₃) (mul_self_ne huc2)) hm
  have htop : u.c * u.c * (u.c * u.c) * (u.c * u.c * (u.c * u.c)) *
      (u.c * u.c * (u.c * u.c) * (u.c * u.c * (u.c * u.c))) +
      2 * σ₅ * (2 * σ₃ * (u.c * u.c * (u.c * u.c)) * mid p) *
        (2 * σ₄ * (u.c * u.c * (u.c * u.c) * (u.c * u.c * (u.c * u.c))) *
          (2 * σ₃ * (u.c * u.c * (u.c * u.c)) * mid p)) ≠ 0 := by
    have hmm := two_mid (p := p)
    have e : ∀ X : F, X * X + 2 * σ₅ * (2 * σ₃ * (u.c * u.c * (u.c * u.c)) * mid p) *
        (2 * σ₄ * X * (2 * σ₃ * (u.c * u.c * (u.c * u.c)) * mid p)) =
        X * X + 4 * σ₄ * σ₅ * (σ₃ * σ₃) * X * ((u.c * u.c * (u.c * u.c)) * (u.c * u.c * (u.c * u.c)))
          * ((2 * mid p) * (2 * mid p)) := by intro X; grind
    rw [e, hmm]
    have hσ3 : σ₃ * σ₃ = 1 := by rcases h₃ with rfl | rfl <;> grind
    rw [hσ3]
    intro h0
    have : (u.c * u.c * (u.c * u.c) * (u.c * u.c * (u.c * u.c))) *
        ((u.c * u.c * (u.c * u.c) * (u.c * u.c * (u.c * u.c))) * (1 + 4 * σ₄ * σ₅)) = 0 := by
      rw [← h0]; grind
    have h1 := cancelL x8 (cancelL x8 this)
    rcases h₄ with rfl | rfl <;> rcases h₅ with rfl | rfl
    · rw [tie_five] at h1; exact five_ne h1
    · rw [tie_three1] at h1; exact three_ne (eq_zero_of_neg h1)
    · rw [tie_three2] at h1; exact three_ne (eq_zero_of_neg h1)
    · rw [tie_five2] at h1; exact five_ne h1
  obtain ⟨ea, eg⟩ := ag_exact_tie (L := fwdP σ₃ H₂ H₃) (H := H₃) (n := 8) (d := 4) (h := 4) h₄
    T3a x8 T3b y4 (by omega) (by omega) (DegLe.of_sub_const T2a.deg)
    ((DegLe.of_sub_const T2b.deg).mono (by omega)) (by omega) htop
  obtain ⟨k, hk1, hk2, hq⟩ := lin2_exact ea eg (by omega) (by omega) hνμ (e := e)
  refine ⟨k, by omega, ?_⟩
  unfold lineQ fwd4; rw [hl1]; exact hq

/-! ## Half of the line -/

/-- Roots on a list: a polynomial of exact degree n vanishes on at most n distinct points. -/
theorem roots_le_list {q : List F} {n : Nat} (hq : Exact q n) {l : List F} (hl : l.Nodup)
    (hz : ∀ t ∈ l, peval q t = 0) : l.length ≤ n := by
  have hroots := roots_le (q := q.take (n + 1)) ⟨coeff q n, coeff_mem_take q n hq.top, hq.top⟩
  have h := hroots l hl (fun t ht => by
    show peval (q.take (n + 1)) t = 0
    rw [peval_take q (n + 1) (fun k hk => hq.deg k (by omega))]; exact hz t ht)
  have hlen : (q.take (n + 1)).length ≤ n + 1 := by simp only [List.length_take]; omega
  omega

/-- **Half of a line.**  Along t ↦ c₀ + uc·t with uc ≠ 0, either sign of the fold is taken at
p/2 distinct points or more. -/
theorem half_count {c₀ uc τ : F} (huc : uc ≠ 0) (hτ : τ = 1 ∨ τ = -1) :
    ∃ l : List F, l.Nodup ∧ p / 2 ≤ l.length ∧ ∀ t ∈ l, sgn (c₀ + uc * t) = τ := by
  let f : F → F := fun t => c₀ + uc * t
  have finj : ∀ x y : F, f x = f y → x = y := fun x y e => by
    have : uc * (x - y) = 0 := by simp only [f] at e; grind
    have := cancelL huc this; grind
  let good : F → Bool := fun t => decide (sgn (f t) = τ)
  refine ⟨(List.finRange p).filter good, (List.nodup_finRange p).filter _, ?_, fun t ht => ?_⟩
  · have htot := List.length_eq_countP_add_countP good (l := List.finRange p)
    rw [List.length_finRange, List.countP_eq_length_filter, List.countP_eq_length_filter] at htot
    let lb := (List.finRange p).filter (fun a => decide ¬good a = true)
    have hnd : (lb.map f).Nodup := RightPairs.nodup_map_of_inj f lb ((List.nodup_finRange p).filter _)
      (fun x _ y _ e => finj x y e)
    have hbad : lb.length ≤ p - p / 2 := by
      rcases hτ with rfl | rfl
      · -- the values with sign −1: below p/2
        have hsub : lb.map f ⊆ (List.range (p / 2)).map (fun k => (Fin.ofNat p k : F)) := by
          intro v hv
          rw [List.mem_map] at hv
          obtain ⟨t, ht, rfl⟩ := hv
          rw [List.mem_filter] at ht
          have hs : ¬sgn (f t) = 1 := by simpa [good] using ht.2
          have hlt : (f t).val < p / 2 := by
            unfold sgn at hs; split at hs
            · exact absurd rfl hs
            · omega
          rw [List.mem_map]
          exact ⟨(f t).val, List.mem_range.mpr hlt, Fin.ext (by
            simp only [Fin.val_ofNat]; exact Nat.mod_eq_of_lt (f t).isLt)⟩
        have := List.Nodup.length_le_of_subset hnd hsub
        rw [List.length_map, List.length_map, List.length_range] at this
        omega
      · -- the values with sign 1: from p/2 on
        have hsub : lb.map f ⊆
            (List.range (p - p / 2)).map (fun k => (Fin.ofNat p (p / 2 + k) : F)) := by
          intro v hv
          rw [List.mem_map] at hv
          obtain ⟨t, ht, rfl⟩ := hv
          rw [List.mem_filter] at ht
          have hs : ¬sgn (f t) = -1 := by simpa [good] using ht.2
          have hge : p / 2 ≤ (f t).val := by
            unfold sgn at hs; split at hs
            · assumption
            · exact absurd rfl hs
          rw [List.mem_map]
          refine ⟨(f t).val - p / 2, List.mem_range.mpr (by have := (f t).isLt; omega),
            Fin.ext ?_⟩
          simp only [Fin.val_ofNat]
          rw [show p / 2 + ((f t).val - p / 2) = (f t).val by omega]
          exact Nat.mod_eq_of_lt (f t).isLt
        have := List.Nodup.length_le_of_subset hnd hsub
        rw [List.length_map, List.length_map, List.length_range] at this
        exact this
    have : lb.length = ((List.finRange p).filter (fun a => decide ¬good a = true)).length := rfl
    omega
  · rw [List.mem_filter] at ht; simpa [good, f] using ht.2

/-- The forward steps with the first sign named. -/
theorem fwd4_eval_sig (h₀ h₁ : List F × List F) (t : F) :
    ∃ σ₂ σ₃ σ₄ : F, (σ₂ = 1 ∨ σ₂ = -1) ∧ (σ₃ = 1 ∨ σ₃ = -1) ∧ (σ₄ = 1 ∨ σ₄ = -1) ∧
      feistel4 ⟨peval h₀.1 t, peval h₀.2 t, peval h₁.1 t, peval h₁.2 t⟩ =
        ⟨peval (fwd4 (sig (peval h₁.1 t, peval h₁.2 t)) σ₂ σ₃ σ₄ h₀ h₁).1.1 t,
          peval (fwd4 (sig (peval h₁.1 t, peval h₁.2 t)) σ₂ σ₃ σ₄ h₀ h₁).1.2 t,
          peval (fwd4 (sig (peval h₁.1 t, peval h₁.2 t)) σ₂ σ₃ σ₄ h₀ h₁).2.1 t,
          peval (fwd4 (sig (peval h₁.1 t, peval h₁.2 t)) σ₂ σ₃ σ₄ h₀ h₁).2.2 t⟩ := by
  let σ₁ := sig (peval h₁.1 t, peval h₁.2 t)
  let h₂ := fwdP σ₁ h₀ h₁
  let σ₂ := sig (peval h₂.1 t, peval h₂.2 t)
  let h₃ := fwdP σ₂ h₁ h₂
  let σ₃ := sig (peval h₃.1 t, peval h₃.2 t)
  let h₄ := fwdP σ₃ h₂ h₃
  let σ₄ := sig (peval h₄.1 t, peval h₄.2 t)
  refine ⟨σ₂, σ₃, σ₄, sig_cases _, sig_cases _, sig_cases _, ?_⟩
  simp only [feistel4]
  rw [fwd_eval h₀ h₁ t, fwd_eval h₁ h₂ t, fwd_eval h₂ h₃ t, fwd_eval h₃ h₄ t]
  rfl

/-- **Horizontal lines.**  Along a line with d fixed and c moving, no nonzero
ν·a′ + μ·(c′ − 143·a′) is constant, once p > 1025.  If d ≠ m, one value σ of the first fold's sign
makes every pattern separate, and the first sign takes that value on p/2 points or more. -/
theorem line_core_horiz (hp : 1025 < p) (K : Key p) {x₀ u : St p} (hud : u.d = 0)
    (huc : u.c ≠ 0) {ν μ e : F} (hνμ : ¬(ν = 0 ∧ μ = 0))
    (h : ∀ t, ν * (crossMix K (feistel4 (ln x₀ u t))).a +
      μ * ((crossMix K (feistel4 (ln x₀ u t))).c - (crossMix K (feistel4 (ln x₀ u t))).a * 143) =
        e) : False := by
  by_cases hd0 : x₀.d = mid p
  · by_cases hb : x₀.b = 0 ∧ u.b = 0
    · exact line_core_of (by omega) K (fun σ₁ σ₂ σ₃ σ₄ σ₅ _ _ h₃ h₄ h₅ =>
        lineQ_exact_horiz_tie hud huc hd0 hb.1 hb.2 hνμ (σ₁ := σ₁) (σ₂ := σ₂) h₃ h₄ h₅) h
    · exact line_core_of (by omega) K (fun σ₁ σ₂ σ₃ σ₄ σ₅ _ h₂ h₃ h₄ h₅ =>
        lineQ_exact_horiz hud huc hνμ h₄ h₅ (by
          rw [hd0]
          by_cases hb0 : x₀.b = 0
          · left; intro h0; exact hb ⟨hb0, by grind⟩
          · right; intro h0; exact hb0 (by grind)) h₂ h₃) h
  · obtain ⟨σg, hσg, hβ⟩ : ∃ σg : F, (σg = 1 ∨ σg = -1) ∧
        u.b + 2 * σg * u.c * (x₀.d - mid p) ≠ 0 := by
      by_cases h1 : u.b + 2 * 1 * u.c * (x₀.d - mid p) = 0
      · refine ⟨-1, Or.inr rfl, fun h2 => ?_⟩
        have h4 : (4 : F) * (u.c * (x₀.d - mid p)) = 0 := by grind
        have := cancelL Modulus.four_ne_zero h4
        rcases (Modulus.good (p := p)).dom _ _ this with h | h
        · exact huc h
        · exact hd0 (by grind)
      · exact ⟨1, Or.inl rfl, h1⟩
    let TT := both (fun σ₂ => both (fun σ₃ => both (fun σ₄ => both (fun σ₅ =>
      lineQ ν μ e x₀ u σg σ₂ σ₃ σ₄ σ₅))))
    obtain ⟨D, hD, hT⟩ : ∃ D, D ≤ 2 * (2 * (2 * (2 * 32))) ∧ Exact TT D :=
      Exact.both (fun σ₂ h₂ => Exact.both (fun σ₃ h₃ => Exact.both (fun σ₄ h₄ =>
        Exact.both (fun σ₅ h₅ => lineQ_exact_horiz hud huc hνμ h₄ h₅ (Or.inl hβ) h₂ h₃))))
    obtain ⟨l, hnd, hlen, hl⟩ := half_count (c₀ := x₀.c) huc (τ := σg * sgn x₀.d)
      (pm_mul hσg (sgn_cases _))
    have hroots : ∀ t ∈ l, peval TT t = 0 := by
      intro t ht
      have hsig : sig (peval (lh1 x₀ u).1 t, peval (lh1 x₀ u).2 t) = σg := by
        have e1 := hl t ht
        simp only [lh1, peval_lin, hud, sig]
        rw [show x₀.c + t * u.c = x₀.c + u.c * t by grind, show x₀.d + t * 0 = x₀.d by grind, e1]
        have := sgn_mul_self x₀.d; grind
      obtain ⟨σ₂, σ₃, σ₄, h₂, h₃, h₄, hev⟩ := fwd4_eval_sig (lh0 x₀ u) (lh1 x₀ u) t
      rw [hsig] at hev
      have ht := h t
      rw [ln_eval, hev] at ht
      obtain ⟨ca, cg⟩ := cm_eval K (fwd4 σg σ₂ σ₃ σ₄ (lh0 x₀ u) (lh1 x₀ u)).1
        (fwd4 σg σ₂ σ₃ σ₄ (lh0 x₀ u) (lh1 x₀ u)).2 t
      rw [cg, ca] at ht
      have hq : peval (lineQ ν μ e x₀ u σg σ₂ σ₃ σ₄
          (sig (peval (fwd4 σg σ₂ σ₃ σ₄ (lh0 x₀ u) (lh1 x₀ u)).1.2 t,
            peval (fwd4 σg σ₂ σ₃ σ₄ (lh0 x₀ u) (lh1 x₀ u)).2.2 t))) t = 0 := by
        simp only [lineQ, peval_lin2]; grind
      exact peval_both_zero h₂ (peval_both_zero h₃ (peval_both_zero h₄
        (peval_both_zero (sig_cases _) hq)))
    have := roots_le_list hT hnd hroots
    omega

/-! ## The round -/

/-- **Theorem K, lines with (c, d) moving.**  For every prime p ≡ 3 (mod 4) above 1025 and
every key with `Key.Lin`: no round maps a line into a line when (c, d) moves along it after the
SL(2) step.  The XOR steps are not used. -/
theorem round_no_line_cdmove (hp : 1025 < p) {K : Key p} (hK : K.Lin) {x₀ u w₀ w₁ : St p}
    (hu : (sl2Step K.M u).c ≠ 0 ∨ (sl2Step K.M u).d ≠ 0)
    (h : ∀ t, ∃ s, round K (ln x₀ u t) = ln w₀ w₁ s) : False := by
  obtain ⟨ν, μ, e, hνμ, hc⟩ := round_line_core hK h
  by_cases hd : (sl2Step K.M u).d = 0
  · have hc' : (sl2Step K.M u).c ≠ 0 := by
      rcases hu with h | h
      · exact h
      · exact absurd hd h
    exact line_core_horiz hp K hd hc' hνμ hc
  · exact line_core_of (by omega) K (fun σ₁ σ₂ σ₃ σ₄ σ₅ h₁ h₂ h₃ h₄ h₅ =>
      lineQ_exact_dmove (by omega) hd hνμ h₁ h₂ h₃ h₄ h₅) hc

end MonsterHash.Shape
