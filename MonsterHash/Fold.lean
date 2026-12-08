/-
Theorem B: the differential structure of MonsterHash's Burning-Ship fold.

    bs_fold(x, y) = ( |x-m|^2 - |y-m|^2 + x ,  2|x-m||y-m| + y )  mod p,   m = p // 2

with `|.|` taken on the integer representative in `[0, p)`, exactly as in
monster_hash_v08.py.  For an input difference Δ = (a, b) ≠ 0 and output
difference Δ' = (a', b'), a *solution* is a point z with
F(z + Δ) - F(z) = Δ'  (all arithmetic mod p).

Proved here, for any modulus `p` satisfying `Good p` (odd, ≥ 3, a field in
which -1 is not a square — i.e. a prime p ≡ 3 mod 4; see Fermat.lean):

* Mirror pairs (Δ' = Δ = (a,0) or (0,b)): the solutions are exactly one line,
  p points.  (`mirror_x_iff`, `mirror_y_iff`, `mirror_x_count`, `mirror_y_count`)
* Every other pair: at most 6 solutions.  (`nonmirror_le_six`)
* Hence the maximum differential count is exactly p, attained only on mirror
  pairs: maximum differential probability p / p^2 = 1/p.  (`max_differential`)

Proof idea: |x-m|^2 = (x-m)^2 removes the absolute value from the first
coordinate, so its difference is *linear*.  In the second coordinate,
|x-m||y-m| = σ (x-m)(y-m) with σ = ±1 fixed on each quadrant.  Split solutions
by (σ at z, σ at z+Δ):
  * equal signs  -> a 2x2 linear system with determinant 4σ(a^2+b^2) ≠ 0: ≤ 1 each;
  * opposite signs -> a line meeting a hyperbola PQ = const: ≤ 2 each,
    unless the line is an asymptote — which happens exactly at mirror pairs.
Total ≤ 1 + 1 + 2 + 2 = 6.
-/
import MonsterHash.Basic

namespace MonsterHash.Fold
open MonsterHash

variable {p : Nat} [NeZero p]

/-! ## The fold, exactly as in the reference implementation -/

/-- Python: `abs(x % mod - mod // 2)` for `x` in `[0, mod)`. -/
def absHalf (x : Fin p) : Nat := if p / 2 ≤ x.val then x.val - p / 2 else p / 2 - x.val

/-- `bs_fold(x, y, mod)` from monster_hash_v08.py, for `x, y` in `[0, mod)`. -/
def bsFold (x y : Fin p) : Fin p × Fin p :=
  (Fin.ofNat p (absHalf x * absHalf x) - Fin.ofNat p (absHalf y * absHalf y) + x,
   2 * Fin.ofNat p (absHalf x * absHalf y) + y)

/-- Sign of `x - m` on the integer representative: `+1` on the upper half. -/
def sgn (x : Fin p) : Fin p := if p / 2 ≤ x.val then 1 else -1

/-- `x - m` in `𝔽_p`. -/
def ctr (x : Fin p) : Fin p := x - Fin.ofNat p (p / 2)

theorem ofNat_absHalf (x : Fin p) : Fin.ofNat p (absHalf x) = sgn x * ctr x := by
  unfold absHalf sgn ctr
  split
  · rename_i h; rw [ofNat_sub h, ofNat_val]; grind
  · rename_i h; rw [ofNat_sub (by omega), ofNat_val]; grind

theorem sgn_mul_self (x : Fin p) : sgn x * sgn x = 1 := by
  unfold sgn; split <;> grind

theorem sgn_cases (x : Fin p) : sgn x = 1 ∨ sgn x = -1 := by
  unfold sgn; split <;> simp

/-- First coordinate: no absolute value left — `|x-m|^2 = (x-m)^2`. -/
theorem bsFold_fst (x y : Fin p) : (bsFold x y).1 = ctr x * ctr x - ctr y * ctr y + x := by
  have hx := sgn_mul_self x
  have hy := sgn_mul_self y
  simp only [bsFold, ofNat_mul, ofNat_absHalf]
  grind

/-- Second coordinate: the sign enters only through `σ = sgn x * sgn y`. -/
theorem bsFold_snd (x y : Fin p) :
    (bsFold x y).2 = 2 * (sgn x * sgn y) * ctr x * ctr y + y := by
  simp only [bsFold, ofNat_mul, ofNat_absHalf]
  grind

theorem ctr_add (x a : Fin p) : ctr (x + a) = ctr x + a := by unfold ctr; grind

theorem ctr_inj {x y : Fin p} (h : ctr x = ctr y) : x = y := by unfold ctr at h; grind

/-! ## The hypotheses on the modulus -/

/-- What the proof needs from `p`: odd, at least 3, no zero divisors, and
`x² + y² = 0 ⇒ x = y = 0` (i.e. -1 is not a square).  Every prime `p ≡ 3 (mod 4)`
satisfies this (`Fermat.lean`), in particular `p = 2^61 - 1` (`M61.lean`). -/
structure Good (p : Nat) [NeZero p] : Prop where
  three_le : 3 ≤ p
  odd : p % 2 = 1
  dom : ∀ x y : Fin p, x * y = 0 → x = 0 ∨ y = 0
  sumsq : ∀ x y : Fin p, x * x + y * y = 0 → x = 0 ∧ y = 0

namespace Good
variable (hp : Good p)
include hp

theorem cancel {c u : Fin p} (hc : c ≠ 0) (h : c * u = 0) : u = 0 :=
  (hp.dom c u h).resolve_left hc

theorem two_ne_zero : (2 : Fin p) ≠ 0 := two_ne_zero_of_three_le hp.three_le

theorem eq_of_mul_left {c u v : Fin p} (hc : c ≠ 0) (h : c * u = c * v) : u = v := by
  have h1 : c * (u - v) = 0 := by grind
  have := hp.cancel hc h1
  grind

theorem eq_of_two_mul {u v : Fin p} (h : 2 * u = 2 * v) : u = v :=
  hp.eq_of_mul_left hp.two_ne_zero h

theorem neg_one_ne_one : (-1 : Fin p) ≠ 1 :=
  fun h => one_ne_neg_one_of_three_le hp.three_le h.symm

/-- `2 m = -1` in `𝔽_p`, where `m = p // 2`. -/
theorem two_mul_half : 2 * Fin.ofNat p (p / 2) = -1 := by
  have h : Fin.ofNat p (p / 2 + p / 2 + 1) = 0 := by
    have : p / 2 + p / 2 + 1 = p := by have := hp.odd; omega
    rw [this, ofNat_self]
  rw [ofNat_add, ofNat_add, ofNat_one] at h
  grind

/-- `2 · ((p+1)/2) = 1`: the inverse of 2. -/
theorem two_mul_inv2 : 2 * Fin.ofNat p ((p + 1) / 2) = 1 := by
  have h : Fin.ofNat p ((p + 1) / 2 + (p + 1) / 2) = 1 := by
    have : (p + 1) / 2 + (p + 1) / 2 = p + 1 := by have := hp.odd; omega
    rw [this, ofNat_add, ofNat_self, ofNat_one]; grind
  rw [ofNat_add] at h
  grind

end Good

theorem sub_ne_zero_of_ne {x y : Fin p} (h : x ≠ y) : x - y ≠ 0 := by
  intro h'; apply h; grind

/-! ## Differential equations -/

/-- `z` solves `F(z + Δ) - F(z) = Δ'` with `Δ = (a, b)`, `Δ' = (a', b')`. -/
def Sol (a b a' b' : Fin p) (z : Fin p × Fin p) : Prop :=
  (bsFold (z.1 + a) (z.2 + b)).1 - (bsFold z.1 z.2).1 = a' ∧
  (bsFold (z.1 + a) (z.2 + b)).2 - (bsFold z.1 z.2).2 = b'

/-- The quadrant sign `σ(z) = sgn x · sgn y`. -/
def sig (z : Fin p × Fin p) : Fin p := sgn z.1 * sgn z.2

/-- `z + Δ`. -/
def shift (a b : Fin p) (z : Fin p × Fin p) : Fin p × Fin p := (z.1 + a, z.2 + b)

theorem sig_cases (z : Fin p × Fin p) : sig z = 1 ∨ sig z = -1 := by
  unfold sig
  rcases sgn_cases z.1 with h1 | h1 <;> rcases sgn_cases z.2 with h2 | h2 <;>
    rw [h1, h2] <;> grind

theorem sig_mul_self (z : Fin p × Fin p) : sig z * sig z = 1 := by
  rcases sig_cases z with h | h <;> rw [h] <;> grind

/-- The first equation is linear and sign-free. -/
theorem sol_E1 {a b a' b' : Fin p} {z : Fin p × Fin p} (h : Sol a b a' b' z) :
    2 * a * ctr z.1 + a * a - 2 * b * ctr z.2 - b * b + a = a' := by
  have h1 := h.1
  rw [bsFold_fst, bsFold_fst, ctr_add, ctr_add] at h1
  grind

/-- The second equation, with the quadrant signs at `z` and at `z + Δ`. -/
theorem sol_E2 {a b a' b' : Fin p} {z : Fin p × Fin p} (h : Sol a b a' b' z) :
    2 * sig (shift a b z) * (ctr z.1 + a) * (ctr z.2 + b) + b
      - 2 * sig z * ctr z.1 * ctr z.2 = b' := by
  have h2 := h.2
  rw [bsFold_snd, bsFold_snd, ctr_add, ctr_add] at h2
  unfold sig shift
  grind

/-! ## Same signs at `z` and `z + Δ`: at most one solution per sign -/

theorem same_class_unique (hp : Good p) {a b a' b' : Fin p} (hab : ¬(a = 0 ∧ b = 0))
    {z w : Fin p × Fin p} (hz : Sol a b a' b' z) (hw : Sol a b a' b' w) {s : Fin p}
    (hs : s * s = 1) (hz1 : sig z = s) (hz2 : sig (shift a b z) = s)
    (hw1 : sig w = s) (hw2 : sig (shift a b w) = s) : z = w := by
  have e1 := sol_E1 hz
  have e2 := sol_E2 hz
  have f1 := sol_E1 hw
  have f2 := sol_E2 hw
  rw [hz1, hz2] at e2
  rw [hw1, hw2] at f2
  have hn : a * a + b * b ≠ 0 := fun h => hab (hp.sumsq a b h)
  have hX : 2 * ((a * a + b * b) * (ctr z.1 - ctr w.1)) = 0 := by grind
  have hY : 2 * ((a * a + b * b) * (ctr z.2 - ctr w.2)) = 0 := by grind
  have hX0 := hp.cancel hn (hp.cancel hp.two_ne_zero hX)
  have hY0 := hp.cancel hn (hp.cancel hp.two_ne_zero hY)
  have h1 : z.1 = w.1 := ctr_inj (by grind)
  have h2 : z.2 = w.2 := ctr_inj (by grind)
  exact Prod.ext h1 h2

/-! ## Opposite signs: a line meets a hyperbola — at most two solutions -/

/-- Mirror pairs: `Δ' = Δ` and `Δ` axis-aligned. -/
def Mirror (a b a' b' : Fin p) : Prop :=
  (b = 0 ∧ a' = a ∧ b' = 0) ∨ (a = 0 ∧ a' = 0 ∧ b' = b)

/-- The algebraic core: three points on the line `aP - bQ = k₁` and the
hyperbola `PQ = k₂`.  Unless the line is an asymptote (`a = 0` or `b = 0`
with `k₁ = k₂ = 0`), two of them coincide. -/
theorem line_hyperbola (hp : Good p) {a b k₁ k₂ : Fin p} (hab : ¬(a = 0 ∧ b = 0))
    (hdeg : ¬((a = 0 ∨ b = 0) ∧ k₁ = 0 ∧ k₂ = 0))
    {P₁ Q₁ P₂ Q₂ P₃ Q₃ : Fin p}
    (L₁ : a * P₁ - b * Q₁ = k₁) (L₂ : a * P₂ - b * Q₂ = k₁) (L₃ : a * P₃ - b * Q₃ = k₁)
    (H₁ : P₁ * Q₁ = k₂) (H₂ : P₂ * Q₂ = k₂) (H₃ : P₃ * Q₃ = k₂) :
    (P₁ = P₂ ∧ Q₁ = Q₂) ∨ (P₁ = P₃ ∧ Q₁ = Q₃) ∨ (P₂ = P₃ ∧ Q₂ = Q₃) := by
  by_cases ha : a = 0
  · have hb : b ≠ 0 := fun hb => hab ⟨ha, hb⟩
    subst ha
    have q12 : Q₁ = Q₂ := hp.eq_of_mul_left hb (by grind)
    by_cases hQ : Q₁ = 0
    · exfalso
      apply hdeg
      exact ⟨Or.inl rfl, by grind, by grind⟩
    · left
      refine ⟨?_, q12⟩
      have h0 : Q₁ * (P₁ - P₂) = 0 := by grind
      have := hp.cancel hQ h0
      grind
  · by_cases hb : b = 0
    · subst hb
      have p12 : P₁ = P₂ := hp.eq_of_mul_left ha (by grind)
      by_cases hP : P₁ = 0
      · exfalso
        apply hdeg
        exact ⟨Or.inr rfl, by grind, by grind⟩
      · left
        refine ⟨p12, ?_⟩
        have h0 : P₁ * (Q₁ - Q₂) = 0 := by grind
        have := hp.cancel hP h0
        grind
    · by_cases h12 : Q₁ = Q₂
      · exact Or.inl ⟨hp.eq_of_mul_left ha (by grind), h12⟩
      by_cases h13 : Q₁ = Q₃
      · exact Or.inr (Or.inl ⟨hp.eq_of_mul_left ha (by grind), h13⟩)
      by_cases h23 : Q₂ = Q₃
      · exact Or.inr (Or.inr ⟨hp.eq_of_mul_left ha (by grind), h23⟩)
      exfalso
      have e12 : (Q₁ - Q₂) * (b * (Q₁ + Q₂) + k₁) = 0 := by grind
      have e13 : (Q₁ - Q₃) * (b * (Q₁ + Q₃) + k₁) = 0 := by grind
      have s12 := hp.cancel (sub_ne_zero_of_ne h12) e12
      have s13 := hp.cancel (sub_ne_zero_of_ne h13) e13
      have h0 : b * (Q₂ - Q₃) = 0 := by grind
      have := hp.cancel hb h0
      exact h23 (by grind)

theorem mixed_class_le_two (hp : Good p) {a b a' b' : Fin p} (hab : ¬(a = 0 ∧ b = 0))
    (hnm : ¬Mirror a b a' b') {t : Fin p} (ht : t * t = 1)
    {z₁ z₂ z₃ : Fin p × Fin p}
    (h₁ : Sol a b a' b' z₁) (h₂ : Sol a b a' b' z₂) (h₃ : Sol a b a' b' z₃)
    (c₁ : sig z₁ = -t ∧ sig (shift a b z₁) = t)
    (c₂ : sig z₂ = -t ∧ sig (shift a b z₂) = t)
    (c₃ : sig z₃ = -t ∧ sig (shift a b z₃) = t) :
    z₁ = z₂ ∨ z₁ = z₃ ∨ z₂ = z₃ := by
  -- line:      a P - b Q = a' - a
  -- hyperbola: P Q = t (b' - b) - a b,      P = 2(x-m) + a,  Q = 2(y-m) + b
  have L : ∀ z, Sol a b a' b' z →
      a * (2 * ctr z.1 + a) - b * (2 * ctr z.2 + b) = a' - a := by
    intro z hz; have := sol_E1 hz; grind
  have H : ∀ z, Sol a b a' b' z → sig z = -t → sig (shift a b z) = t →
      (2 * ctr z.1 + a) * (2 * ctr z.2 + b) = t * (b' - b) - a * b := by
    intro z hz hs1 hs2
    have e := sol_E2 hz
    rw [hs1, hs2] at e
    grind
  have pt : ∀ z w : Fin p × Fin p, 2 * ctr z.1 + a = 2 * ctr w.1 + a →
      2 * ctr z.2 + b = 2 * ctr w.2 + b → z = w := by
    intro z w h1 h2
    exact Prod.ext (ctr_inj (hp.eq_of_two_mul (by grind)))
      (ctr_inj (hp.eq_of_two_mul (by grind)))
  have ht0 : t ≠ 0 := by intro h; rw [h] at ht; grind
  have hdeg : ¬((a = 0 ∨ b = 0) ∧ a' - a = 0 ∧ t * (b' - b) - a * b = 0) := by
    rintro ⟨hab0, hk1, hk2⟩
    apply hnm
    rcases hab0 with ha | hb
    · subst ha
      right
      refine ⟨rfl, by grind, ?_⟩
      have : t * (b' - b) = 0 := by grind
      have := hp.cancel ht0 this
      grind
    · subst hb
      left
      refine ⟨rfl, by grind, ?_⟩
      have : t * b' = 0 := by grind
      exact hp.cancel ht0 this
  rcases line_hyperbola hp hab hdeg (L z₁ h₁) (L z₂ h₂) (L z₃ h₃)
      (H z₁ h₁ c₁.1 c₁.2) (H z₂ h₂ c₂.1 c₂.2) (H z₃ h₃ c₃.1 c₃.2) with
    ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩
  · exact Or.inl (pt _ _ e1 e2)
  · exact Or.inr (Or.inl (pt _ _ e1 e2))
  · exact Or.inr (Or.inr (pt _ _ e1 e2))

/-! ## Counting with duplicate-free lists -/

theorem length_le_one {α : Type} {l : List α} (hl : l.Nodup)
    (h : ∀ x ∈ l, ∀ y ∈ l, x = y) : l.length ≤ 1 := by
  match l, hl, h with
  | [], _, _ => simp
  | [_], _, _ => simp
  | x :: y :: t, hl, h =>
    exfalso
    have hxy := h x (by simp) y (by simp)
    rw [List.nodup_cons] at hl
    exact hl.1 (hxy ▸ List.mem_cons_self ..)

theorem length_le_two {α : Type} {l : List α} (hl : l.Nodup)
    (h : ∀ x ∈ l, ∀ y ∈ l, ∀ z ∈ l, x = y ∨ x = z ∨ y = z) : l.length ≤ 2 := by
  match l, hl, h with
  | [], _, _ => simp
  | [_], _, _ => simp
  | [_, _], _, _ => simp
  | x :: y :: z :: t, hl, h =>
    exfalso
    have hxyz := h x (by simp) y (by simp) z (by simp)
    rw [List.nodup_cons, List.nodup_cons] at hl
    rcases hxyz with e | e | e
    · exact hl.1 (e ▸ List.mem_cons_self ..)
    · exact hl.1 (e ▸ List.mem_cons_of_mem _ (List.mem_cons_self ..))
    · exact hl.2.1 (e ▸ List.mem_cons_self ..)

theorem length_split {α : Type} (l : List α) (f : α → Bool) :
    l.length = (l.filter f).length + (l.filter (fun x => !f x)).length := by
  induction l with
  | nil => simp
  | cons x t ih =>
    simp only [List.filter_cons, List.length_cons]
    cases f x <;> simp <;> omega

/-- **Non-mirror differentials have at most 6 solutions.** -/
theorem nonmirror_le_six (hp : Good p) {a b a' b' : Fin p} (hab : ¬(a = 0 ∧ b = 0))
    (hnm : ¬Mirror a b a' b') (L : List (Fin p × Fin p)) (hL : L.Nodup)
    (hsol : ∀ z ∈ L, Sol a b a' b' z) : L.length ≤ 6 := by
  let c1 : Fin p × Fin p → Bool := fun z => decide (sig z = 1)
  let c2 : Fin p × Fin p → Bool := fun z => decide (sig (shift a b z) = 1)
  have sig_of : ∀ z, c1 z = false → sig z = -1 := by
    intro z hz
    rcases sig_cases z with h | h
    · simp [c1, h] at hz
    · exact h
  have sig_of2 : ∀ z, c2 z = false → sig (shift a b z) = -1 := by
    intro z hz
    rcases sig_cases (shift a b z) with h | h
    · simp [c2, h] at hz
    · exact h
  have one_of : ∀ z, c1 z = true → sig z = 1 := by intro z hz; simpa [c1] using hz
  have one_of2 : ∀ z, c2 z = true → sig (shift a b z) = 1 := by
    intro z hz; simpa [c2] using hz
  have hm1 : (1 : Fin p) * 1 = 1 := by grind
  have hm2 : (-1 : Fin p) * -1 = 1 := by grind
  have nd : ∀ l : List (Fin p × Fin p), l.Sublist L → l.Nodup := fun l hl => hL.sublist hl
  rw [length_split L c1, length_split (L.filter c1) c2,
    length_split (L.filter (fun z => !c1 z)) c2]
  -- σ = τ = +1
  have A : ((L.filter c1).filter c2).length ≤ 1 := by
    apply length_le_one (nd _ ((List.filter_sublist).trans List.filter_sublist))
    intro z hz w hw
    simp only [List.mem_filter] at hz hw
    exact same_class_unique hp hab (hsol z hz.1.1) (hsol w hw.1.1) hm1
      (one_of z hz.1.2) (one_of2 z hz.2) (one_of w hw.1.2) (one_of2 w hw.2)
  -- σ = τ = -1
  have D : ((L.filter (fun z => !c1 z)).filter (fun z => !c2 z)).length ≤ 1 := by
    apply length_le_one (nd _ ((List.filter_sublist).trans List.filter_sublist))
    intro z hz w hw
    simp only [List.mem_filter, Bool.not_eq_true'] at hz hw
    exact same_class_unique hp hab (hsol z hz.1.1) (hsol w hw.1.1) hm2
      (sig_of z hz.1.2) (sig_of2 z hz.2) (sig_of w hw.1.2) (sig_of2 w hw.2)
  -- σ = +1, τ = -1   (t = -1)
  have B : ((L.filter c1).filter (fun z => !c2 z)).length ≤ 2 := by
    apply length_le_two (nd _ ((List.filter_sublist).trans List.filter_sublist))
    intro z hz w hw u hu
    simp only [List.mem_filter, Bool.not_eq_true'] at hz hw hu
    have hneg : -(-1 : Fin p) = 1 := by grind
    exact mixed_class_le_two hp hab hnm hm2 (hsol z hz.1.1) (hsol w hw.1.1) (hsol u hu.1.1)
      ⟨by rw [one_of z hz.1.2, hneg], sig_of2 z hz.2⟩
      ⟨by rw [one_of w hw.1.2, hneg], sig_of2 w hw.2⟩
      ⟨by rw [one_of u hu.1.2, hneg], sig_of2 u hu.2⟩
  -- σ = -1, τ = +1   (t = +1)
  have C : ((L.filter (fun z => !c1 z)).filter c2).length ≤ 2 := by
    apply length_le_two (nd _ ((List.filter_sublist).trans List.filter_sublist))
    intro z hz w hw u hu
    simp only [List.mem_filter, Bool.not_eq_true'] at hz hw hu
    exact mixed_class_le_two hp hab hnm hm1 (hsol z hz.1.1) (hsol w hw.1.1) (hsol u hu.1.1)
      ⟨sig_of z hz.1.2, one_of2 z hz.2⟩
      ⟨sig_of w hw.1.2, one_of2 w hw.2⟩
      ⟨sig_of u hu.1.2, one_of2 u hu.2⟩
  omega

/-! ## Mirror pairs: exactly a line of `p` solutions -/

/-- `x + x' + 1 = 0` in `𝔽_p` with both in `[0,p)` forces `x + x' = p - 1`. -/
theorem val_add_eq_of_add_one_eq_zero {x x' : Fin p} (h : x' + x + 1 = 0) :
    x'.val + x.val + 1 = p := by
  have h1 : Fin.ofNat p (x'.val + x.val + 1) = 0 := by
    rw [ofNat_add, ofNat_add, ofNat_val, ofNat_val, ofNat_one]; exact h
  have h2 : p ∣ x'.val + x.val + 1 := by
    have := congrArg Fin.val h1
    rw [Fin.val_ofNat] at this
    exact Nat.dvd_of_mod_eq_zero (by simpa using this)
  obtain ⟨k, hk⟩ := h2
  have hx := x.isLt
  have hx' := x'.isLt
  have hlt : p * k < p * 2 := by omega
  have hk2 : k < 2 := Nat.lt_of_mul_lt_mul_left hlt
  have hk0 : k ≠ 0 := by rintro rfl; simp at hk
  have hk1 : k = 1 := by omega
  rw [hk, hk1, Nat.mul_one]

/-- Reflection law: if `x + x' = p - 1` then `|x - m| = |x' - m|`. -/
theorem absHalf_reflect (hp : Good p) {x x' : Fin p} (h : x' + x + 1 = 0) :
    absHalf x' = absHalf x := by
  have hv := val_add_eq_of_add_one_eq_zero h
  have ho := hp.odd
  unfold absHalf
  split <;> split <;> omega

theorem mirror_x_iff (hp : Good p) {a : Fin p} (ha : a ≠ 0) (z : Fin p × Fin p) :
    Sol a 0 a 0 z ↔ 2 * z.1 + a + 1 = 0 := by
  have h2m := hp.two_mul_half
  constructor
  · intro h
    have e := sol_E1 h
    have h0 : a * (2 * ctr z.1 + a) = 0 := by grind
    have := hp.cancel ha h0
    unfold ctr at this
    grind
  · intro h
    have hr : (z.1 + a) + z.1 + 1 = 0 := by grind
    have habs := absHalf_reflect hp hr
    have hy : z.2 + 0 = z.2 := by grind
    unfold Sol bsFold
    rw [hy, habs]
    constructor <;> grind

theorem mirror_y_iff (hp : Good p) {b : Fin p} (hb : b ≠ 0) (z : Fin p × Fin p) :
    Sol 0 b 0 b z ↔ 2 * z.2 + b + 1 = 0 := by
  have h2m := hp.two_mul_half
  constructor
  · intro h
    have e := sol_E1 h
    have h0 : b * (2 * ctr z.2 + b) = 0 := by grind
    have := hp.cancel hb h0
    unfold ctr at this
    grind
  · intro h
    have hr : (z.2 + b) + z.2 + 1 = 0 := by grind
    have habs := absHalf_reflect hp hr
    have hx : z.1 + 0 = z.1 := by grind
    unfold Sol bsFold
    rw [hx, habs]
    constructor <;> grind

/-- The unique solution of `2x + c + 1 = 0`. -/
def root (c : Fin p) : Fin p := -(c + 1) * Fin.ofNat p ((p + 1) / 2)

theorem two_root (hp : Good p) (c x : Fin p) : 2 * x + c + 1 = 0 ↔ x = root c := by
  have hi := hp.two_mul_inv2
  unfold root
  constructor
  · intro h
    apply hp.eq_of_two_mul
    grind
  · intro h; subst h; grind

/-- The solution line `{(x₀, y) : y ∈ 𝔽_p}` (or its transpose), as a list. -/
def lineX (x₀ : Fin p) : List (Fin p × Fin p) := (List.finRange p).map (fun y => (x₀, y))
def lineY (y₀ : Fin p) : List (Fin p × Fin p) := (List.finRange p).map (fun x => (x, y₀))

omit [NeZero p] in
theorem lineX_nodup (x₀ : Fin p) : (lineX x₀).Nodup := by
  unfold lineX
  rw [List.nodup_iff_pairwise_ne]
  apply List.Pairwise.map _ (fun y₁ y₂ (h : y₁ ≠ y₂) e => h (congrArg Prod.snd e))
  exact (List.nodup_iff_pairwise_ne).1 (List.nodup_finRange p)

omit [NeZero p] in
theorem lineY_nodup (y₀ : Fin p) : (lineY y₀).Nodup := by
  unfold lineY
  rw [List.nodup_iff_pairwise_ne]
  apply List.Pairwise.map _ (fun x₁ x₂ (h : x₁ ≠ x₂) e => h (congrArg Prod.fst e))
  exact (List.nodup_iff_pairwise_ne).1 (List.nodup_finRange p)

omit [NeZero p] in
theorem mem_lineX {x₀ : Fin p} {z : Fin p × Fin p} : z ∈ lineX x₀ ↔ z.1 = x₀ := by
  unfold lineX
  simp only [List.mem_map, List.mem_finRange, true_and]
  constructor
  · rintro ⟨y, rfl⟩; rfl
  · intro h; exact ⟨z.2, by rw [← h]⟩

omit [NeZero p] in
theorem mem_lineY {y₀ : Fin p} {z : Fin p × Fin p} : z ∈ lineY y₀ ↔ z.2 = y₀ := by
  unfold lineY
  simp only [List.mem_map, List.mem_finRange, true_and]
  constructor
  · rintro ⟨x, rfl⟩; rfl
  · intro h; exact ⟨z.1, by rw [← h]⟩

/-- **Mirror pair (a,0) → (a,0): exactly `p` solutions**, the vertical line `x = x₀`. -/
theorem mirror_x_count (hp : Good p) {a : Fin p} (ha : a ≠ 0) :
    (∀ z, Sol a 0 a 0 z ↔ z ∈ lineX (root a)) ∧ (lineX (root a)).Nodup ∧
    (lineX (root a)).length = p ∧
    (∀ L : List (Fin p × Fin p), L.Nodup → (∀ z ∈ L, Sol a 0 a 0 z) → L.length ≤ p) := by
  have key : ∀ z, Sol a 0 a 0 z ↔ z ∈ lineX (root a) := by
    intro z; rw [mirror_x_iff hp ha, two_root hp, mem_lineX]
  refine ⟨key, lineX_nodup _, by simp [lineX], ?_⟩
  intro L hL hsol
  have := hL.length_le_of_subset (l₂ := lineX (root a)) (fun z hz => (key z).1 (hsol z hz))
  simpa [lineX] using this

/-- **Mirror pair (0,b) → (0,b): exactly `p` solutions**, the horizontal line `y = y₀`. -/
theorem mirror_y_count (hp : Good p) {b : Fin p} (hb : b ≠ 0) :
    (∀ z, Sol 0 b 0 b z ↔ z ∈ lineY (root b)) ∧ (lineY (root b)).Nodup ∧
    (lineY (root b)).length = p ∧
    (∀ L : List (Fin p × Fin p), L.Nodup → (∀ z ∈ L, Sol 0 b 0 b z) → L.length ≤ p) := by
  have key : ∀ z, Sol 0 b 0 b z ↔ z ∈ lineY (root b) := by
    intro z; rw [mirror_y_iff hp hb, two_root hp, mem_lineY]
  refine ⟨key, lineY_nodup _, by simp [lineY], ?_⟩
  intro L hL hsol
  have := hL.length_le_of_subset (l₂ := lineY (root b)) (fun z hz => (key z).1 (hsol z hz))
  simpa [lineY] using this

/-- **Theorem B.** For every nonzero input difference, every output difference
has at most `p` solutions, and exactly `p` occurs only at mirror pairs; all other
pairs have at most 6.  So the maximum differential probability of the fold is
`p / p² = 1/p`. -/
theorem max_differential (hp : Good p) (h7 : 7 ≤ p) {a b a' b' : Fin p}
    (hab : ¬(a = 0 ∧ b = 0)) (L : List (Fin p × Fin p)) (hL : L.Nodup)
    (hsol : ∀ z ∈ L, Sol a b a' b' z) :
    L.length ≤ p ∧ (L.length = p → Mirror a b a' b') ∧ (¬Mirror a b a' b' → L.length ≤ 6) := by
  by_cases hm : Mirror a b a' b'
  · refine ⟨?_, fun _ => hm, fun h => absurd hm h⟩
    rcases hm with ⟨hb, ha', hb'⟩ | ⟨ha, ha', hb'⟩
    · subst hb hb'
      rw [ha'] at hsol
      have ha : a ≠ 0 := fun h => hab ⟨h, rfl⟩
      exact (mirror_x_count hp ha).2.2.2 L hL hsol
    · subst ha ha'
      rw [hb'] at hsol
      have hb : b ≠ 0 := fun h => hab ⟨rfl, h⟩
      exact (mirror_y_count hp hb).2.2.2 L hL hsol
  · have h6 := nonmirror_le_six hp hab hm L hL hsol
    exact ⟨by omega, fun h => by omega, fun _ => h6⟩

/-! ## The modulus, as a class -/

/-- The hypotheses on the modulus behind Theorems C–G: Theorem B's, bundled as a
class so that later files can carry them implicitly.  Every prime `p ≡ 3 (mod 4)`
with `p ≥ 7` qualifies (`modulus_of_prime` in Fermat.lean), among them `2^61 − 1`
and `2^127 − 1`. -/
class Modulus (p : Nat) [NeZero p] : Prop where
  good : Good p
  seven_le : 7 ≤ p

namespace Modulus
variable [Modulus p]

theorem one_ne_zero : (1 : Fin p) ≠ 0 := by
  intro h
  have h1 := congrArg Fin.val h
  have : (1 : Fin p).val = 1 := by
    show 1 % p = 1
    exact Nat.mod_eq_of_lt (by have := (Modulus.seven_le (p := p)); omega)
  rw [this] at h1
  simp at h1

theorem neg_one_ne_zero : (-1 : Fin p) ≠ 0 := fun h => one_ne_zero (p := p) (by grind)

theorem four_ne_zero : (4 : Fin p) ≠ 0 := by
  have h2 := (Modulus.good (p := p)).two_ne_zero
  intro h
  rcases (Modulus.good (p := p)).dom 2 2 (by grind) with h' | h' <;> exact h2 h'

theorem eight_ne_zero : (8 : Fin p) ≠ 0 := by
  have h2 := (Modulus.good (p := p)).two_ne_zero
  intro h
  rcases (Modulus.good (p := p)).dom 2 4 (by grind) with h' | h'
  · exact h2 h'
  · exact four_ne_zero h'

theorem three_ne_zero : (3 : Fin p) ≠ 0 := by
  intro h
  have h3 := congrArg Fin.val h
  have : (3 : Fin p).val = 3 := by
    show 3 % p = 3
    exact Nat.mod_eq_of_lt (by have := (Modulus.seven_le (p := p)); omega)
  rw [this] at h3
  simp at h3

theorem mul_ne {x y : Fin p} (hx : x ≠ 0) (hy : y ≠ 0) : x * y ≠ 0 := by
  intro h
  rcases (Modulus.good (p := p)).dom x y h with h' | h'
  · exact hx h'
  · exact hy h'

/-- Twice and three times a nonzero element are nonzero.  The ring solver cannot divide by 2 or
3 when `p` is a variable, so contradictions that need it get these facts supplied. -/
theorem two_three_mul_ne {x : Fin p} (h : x ≠ 0) : 2 * x ≠ 0 ∧ 3 * x ≠ 0 :=
  ⟨mul_ne (Modulus.good (p := p)).two_ne_zero h, mul_ne three_ne_zero h⟩

end Modulus

end MonsterHash.Fold
