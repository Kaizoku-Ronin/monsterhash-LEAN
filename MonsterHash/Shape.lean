/-
Theorem J, part 1: where the fold's quadratic part is affine.

Write the fold as F(z) = z + G(z).  With X = x - m and Y = y - m (m = (p - 1)/2),

    G(x, y) = (X² - Y², 2|X||Y|).

A Feistel step (L, R) ↦ (R, L + R + G(R)) maps an affine subspace onto an affine subspace only
where G is affine on what the subspace lets vary (`ShapeSteps.lean`).  This file proves, for
every `Modulus p` (every prime p ≡ 3 (mod 4) with p ≥ 7), exactly where that happens along a
line (`affine_iff`).  For a nonzero functional μ = (μ₁, μ₂) and a line of direction (a, b) ≠ 0,
μ · G is affine along the line if and only if
* μ₂ = 0 and a² = b²: μ ∝ (1, 0) and the line runs in direction (1, 1) or (1, -1); or
* μ₁ = 0 and the line is an axis through the centre, x = m or y = m, where G₂ = 0.

Consequences: G itself is affine along no line (`G_not_affine`), and a nonzero μ · G is affine
on no plane (`gμ_affine_plane`).

Proof of `affine_iff`.
* μ₂ = 0: G₁ = X² - Y² is a polynomial, and its t² coefficient along the line is a² - b².
* μ₂ ≠ 0: write μ₂ G₂ = s(t) P(t) with P = 2 μ₂ X Y and the sign product s(t) = ±1.  If μ · G
  is affine, Q = α + β t - μ₁ G₁ equals s P, so Q² = P².  Then (Q - P)(Q + P) is a quartic
  vanishing on all of 𝔽ₚ, hence zero, and since 𝔽ₚ[t] has no zero divisors, Q = εP for one
  sign ε.  So s(t) = ε wherever X, Y ≠ 0.  On a line that is not an axis this forces a = ±b
  (`sign_lemma`), and then the t² coefficients give ab = 0, a contradiction.
* `sign_lemma`: take the half of 𝔽ₚ (values below m, or above m) that avoids the point where
  the line crosses y = m.  Along x = lo, lo + 1, …, lo + m - 1 the values κx + μ step by κ and
  stay inside one half.  A step of size 2 ≤ |κ| ≤ m cannot stay inside an interval of m points
  for m steps (`chain`), so κ = ±1.
-/
import MonsterHash.Preimage

namespace MonsterHash.Shape
open MonsterHash MonsterHash.Fold

variable {p : Nat} [NeZero p] [Modulus p]

/-! ## Small facts -/

/-- The fold's centre m = (p - 1)/2. -/
def mid (p : Nat) [NeZero p] : Fin p := Fin.ofNat p (p / 2)

theorem seven_le : 7 ≤ p := Modulus.seven_le
theorem p_odd : p % 2 = 1 := (Modulus.good (p := p)).odd
theorem two_ne : (2 : Fin p) ≠ 0 := (Modulus.good (p := p)).two_ne_zero
theorem three_ne : (3 : Fin p) ≠ 0 := Modulus.three_ne_zero
theorem one_ne : (1 : Fin p) ≠ 0 := Modulus.one_ne_zero
theorem neg_one_ne : (-1 : Fin p) ≠ 0 := Modulus.neg_one_ne_zero
theorem mulNZ {x y : Fin p} (hx : x ≠ 0) (hy : y ≠ 0) : x * y ≠ 0 := Modulus.mul_ne hx hy
theorem cancelL {c u : Fin p} (hc : c ≠ 0) (h : c * u = 0) : u = 0 :=
  (Modulus.good (p := p)).cancel hc h
theorem domL {x y : Fin p} (h : x * y = 0) : x = 0 ∨ y = 0 := (Modulus.good (p := p)).dom x y h
theorem eqL {c u v : Fin p} (hc : c ≠ 0) (h : c * u = c * v) : u = v :=
  (Modulus.good (p := p)).eq_of_mul_left hc h

theorem ctr_def (x : Fin p) : ctr x = x - mid p := rfl

theorem ctr_mid : ctr (mid p) = 0 := by rw [ctr_def]; grind

theorem ctr_eq_zero {x : Fin p} : ctr x = 0 ↔ x = mid p := by
  rw [ctr_def]; constructor <;> intro h <;> grind

theorem val_ofNat_lt {n : Nat} (h : n < p) : (Fin.ofNat p n).val = n := by
  simp [Fin.val_ofNat, Nat.mod_eq_of_lt h]

theorem mid_val : (mid p).val = p / 2 := val_ofNat_lt (by have := seven_le (p := p); omega)

theorem sgn_of_le {x : Fin p} (h : p / 2 ≤ x.val) : sgn x = 1 := by unfold sgn; simp [h]

theorem sgn_of_lt {x : Fin p} (h : x.val < p / 2) : sgn x = -1 := by
  unfold sgn; simp [Nat.not_le.2 h]

theorem sgn_nz (x : Fin p) : sgn x ≠ 0 := by
  rcases sgn_cases x with h | h <;> rw [h]
  · exact one_ne
  · exact neg_one_ne

theorem mid_add_one : mid p + 1 = Fin.ofNat p (p / 2 + 1) := by
  rw [ofNat_add, ofNat_one]; rfl

theorem mid_sub_one : mid p - 1 = Fin.ofNat p (p / 2 - 1) := by
  rw [ofNat_sub (by have := seven_le (p := p); omega), ofNat_one]; rfl

theorem sgn_mid_add_one : sgn (mid p + 1) = 1 := by
  rw [mid_add_one]; apply sgn_of_le
  rw [val_ofNat_lt (by have := seven_le (p := p); omega)]; omega

theorem sgn_mid_sub_one : sgn (mid p - 1) = -1 := by
  rw [mid_sub_one]; apply sgn_of_lt
  rw [val_ofNat_lt (by have := seven_le (p := p); omega)]; have := seven_le (p := p); omega

theorem one_val : (1 : Fin p).val = 1 := by
  show (Fin.ofNat p 1).val = 1; exact val_ofNat_lt (by have := seven_le (p := p); omega)

theorem neg_one_eq : (-1 : Fin p) = Fin.ofNat p (p - 1) := by
  have h : Fin.ofNat p (p - 1) + 1 = 0 := by
    rw [← ofNat_one, ← ofNat_add, show p - 1 + 1 = p by have := seven_le (p := p); omega,
      ofNat_self]
  grind

/-! ## Polynomials in one variable -/

/-- A quadratic in t that is affine for every t has no t² term. -/
theorem quad_affine {q₀ q₁ q₂ α β : Fin p}
    (h : ∀ t : Fin p, q₀ + t * q₁ + t * t * q₂ = α + t * β) : q₂ = 0 := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h (-1)
  apply cancelL two_ne
  grind

/-- A quartic vanishing at every point of 𝔽ₚ is zero (p ≥ 5: 2 and 3 are invertible). -/
theorem quartic_zero {c₀ c₁ c₂ c₃ c₄ : Fin p}
    (h : ∀ t : Fin p, c₀ + t * c₁ + t * t * c₂ + t * t * t * c₃ + t * t * t * t * c₄ = 0) :
    c₀ = 0 ∧ c₁ = 0 ∧ c₂ = 0 ∧ c₃ = 0 ∧ c₄ = 0 := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  have h4 := h 4
  have e0 : c₀ = 0 := by grind
  have e4 : c₄ = 0 := by
    have : (2 * (2 * (2 * 3))) * c₄ = 0 := by grind
    exact cancelL (mulNZ two_ne (mulNZ two_ne (mulNZ two_ne three_ne))) this
  have e3 : c₃ = 0 := by
    have : (2 * 3) * c₃ = 0 := by grind
    exact cancelL (mulNZ two_ne three_ne) this
  have e2 : c₂ = 0 := by
    have : 2 * c₂ = 0 := by grind
    exact cancelL two_ne this
  exact ⟨e0, by grind, e2, e3, e4⟩

/-- If the product of two quadratics in t vanishes at every t, one of them is zero. -/
theorem quad_mul_zero {d₀ d₁ d₂ e₀ e₁ e₂ : Fin p}
    (h : ∀ t : Fin p, (d₀ + t * d₁ + t * t * d₂) * (e₀ + t * e₁ + t * t * e₂) = 0) :
    (d₀ = 0 ∧ d₁ = 0 ∧ d₂ = 0) ∨ (e₀ = 0 ∧ e₁ = 0 ∧ e₂ = 0) := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := quartic_zero (c₀ := d₀ * e₀) (c₁ := d₀ * e₁ + d₁ * e₀)
    (c₂ := d₀ * e₂ + d₁ * e₁ + d₂ * e₀) (c₃ := d₁ * e₂ + d₂ * e₁) (c₄ := d₂ * e₂)
    (fun t => by have := h t; grind)
  by_cases hd2 : d₂ = 0
  · by_cases hd1 : d₁ = 0
    · by_cases hd0 : d₀ = 0
      · exact Or.inl ⟨hd0, hd1, hd2⟩
      · right
        have f0 := cancelL hd0 h0
        have f1 := cancelL hd0 (by grind : d₀ * e₁ = 0)
        have f2 := cancelL hd0 (by grind : d₀ * e₂ = 0)
        exact ⟨f0, f1, f2⟩
    · right
      have f2 := cancelL hd1 (by grind : d₁ * e₂ = 0)
      have f1 := cancelL hd1 (by grind : d₁ * e₁ = 0)
      have f0 := cancelL hd1 (by grind : d₁ * e₀ = 0)
      exact ⟨f0, f1, f2⟩
  · right
    have f2 := cancelL hd2 h4
    have f1 := cancelL hd2 (by grind : d₂ * e₁ = 0)
    have f0 := cancelL hd2 (by grind : d₂ * e₀ = 0)
    exact ⟨f0, f1, f2⟩

/-- Multiplication by a nonzero element is onto (pigeonhole). -/
theorem solve {a : Fin p} (ha : a ≠ 0) (x : Fin p) : ∃ t, a * t = x := by
  apply Classical.byContradiction
  intro hno
  let M := (List.finRange p).map (a * ·)
  have hMnd : M.Nodup := by
    rw [List.nodup_iff_pairwise_ne]
    apply List.Pairwise.map _ _ ((List.nodup_iff_pairwise_ne).1 (List.nodup_finRange p))
    intro u v huv hau
    exact huv (eqL ha hau)
  have nd : (x :: M).Nodup := List.nodup_cons.2 ⟨fun hx => hno (by
      obtain ⟨t, -, ht⟩ := List.mem_map.1 hx
      exact ⟨t, ht⟩), hMnd⟩
  have := nd.length_le_of_subset (l₂ := List.finRange p) (fun z _ => List.mem_finRange z)
  simp only [M, List.length_cons, List.length_map, List.length_finRange] at this
  omega

/-- f is affine along the parameter t. -/
def AffAlong (f : Fin p → Fin p) : Prop := ∃ α β : Fin p, ∀ t, f t = α + t * β

theorem AffAlong.of_mul {c : Fin p} (hc : c ≠ 0) {f : Fin p → Fin p}
    (h : AffAlong (fun t => c * f t)) : AffAlong f := by
  obtain ⟨α, β, h⟩ := h
  obtain ⟨d, hd⟩ := solve hc 1
  refine ⟨d * α, d * β, fun t => ?_⟩
  have e := h t
  dsimp only at e
  have : f t = d * (c * f t) := by grind
  rw [this, e]; grind

/-! ## The sign lemma -/

/-- **Chain lemma.**  Steps of a fixed size κ cannot stay inside half of 𝔽ₚ (an interval of
m = p / 2 values, below or above m) for m steps unless κ = ±1. -/
theorem chain {κ : Fin p} (hκ : κ ≠ 0) {lo : Nat} (hlo : lo = 0 ∨ lo = p / 2 + 1)
    (v : Nat → Fin p) (hv : ∀ j, v (j + 1) = v j + κ)
    (hin : ∀ j, j < p / 2 → lo ≤ (v j).val ∧ (v j).val + 1 ≤ lo + p / 2) :
    κ.val = 1 ∨ κ.val = p - 1 := by
  have h7 := seven_le (p := p)
  have hodd := p_odd (p := p)
  have hk0 : 0 < κ.val := by
    rcases Nat.eq_zero_or_pos κ.val with h | h
    · exact absurd (Fin.ext (by simp [h])) hκ
    · exact h
  have hkp := κ.isLt
  have hstep : ∀ j, (v (j + 1)).val = ((v j).val + κ.val) % p := fun j => by
    rw [hv j, Fin.val_add]
  rcases Nat.lt_or_ge (p / 2) κ.val with hk | hk
  · -- κ > m: the values fall by p - κ at each step
    right
    have desc : ∀ j, j < p / 2 → (v j).val + j * (p - κ.val) = (v 0).val := by
      intro j
      induction j with
      | zero => intro _; simp
      | succ j ih =>
        intro hj
        have ih' := ih (by omega)
        have hb := hin j (by omega)
        have hb' := hin (j + 1) hj
        have hs := hstep j
        have hvl := (v j).isLt
        rcases Nat.lt_or_ge ((v j).val + κ.val) p with hlt | hge
        · rw [Nat.mod_eq_of_lt hlt] at hs
          omega
        · rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)] at hs
          rw [Nat.add_mul, Nat.one_mul]
          omega
    have h1 := desc (p / 2 - 1) (by omega)
    have hb0 := hin 0 (by omega)
    have hb1 := hin (p / 2 - 1) (by omega)
    apply Classical.byContradiction
    intro hne
    have h2 : 2 ≤ p - κ.val := by omega
    have := Nat.mul_le_mul_left (p / 2 - 1) h2
    omega
  · -- κ ≤ m: the values rise by κ at each step
    left
    have asc : ∀ j, j < p / 2 → (v j).val = (v 0).val + j * κ.val := by
      intro j
      induction j with
      | zero => intro _; simp
      | succ j ih =>
        intro hj
        have ih' := ih (by omega)
        have hb := hin j (by omega)
        have hb' := hin (j + 1) hj
        have hs := hstep j
        have hvl := (v j).isLt
        rcases Nat.lt_or_ge ((v j).val + κ.val) p with hlt | hge
        · rw [Nat.mod_eq_of_lt hlt] at hs
          rw [Nat.add_mul, Nat.one_mul]
          omega
        · rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)] at hs
          omega
    have h1 := asc (p / 2 - 1) (by omega)
    have hb0 := hin 0 (by omega)
    have hb1 := hin (p / 2 - 1) (by omega)
    apply Classical.byContradiction
    intro hne
    have h2 : 2 ≤ κ.val := by omega
    have := Nat.mul_le_mul_left (p / 2 - 1) h2
    omega

/-- **Sign lemma.**  If sgn x · sgn (κ x + μ) takes a single value wherever neither x nor
κ x + μ is the centre, then κ = ±1. -/
theorem sign_lemma {κ μ ε : Fin p} (hκ : κ ≠ 0)
    (h : ∀ x, x ≠ mid p → κ * x + μ ≠ mid p → sgn x * sgn (κ * x + μ) = ε) :
    κ = 1 ∨ κ = -1 := by
  have h7 := seven_le (p := p)
  have hodd := p_odd (p := p)
  -- the crossing xs, where κ xs + μ = m
  obtain ⟨xs, hxs⟩ := solve hκ (mid p - μ)
  -- the half of 𝔽ₚ that avoids xs
  obtain ⟨lo, hlo, hlo_xs⟩ : ∃ lo : Nat, (lo = 0 ∨ lo = p / 2 + 1) ∧
      ∀ j, j < p / 2 → lo + j ≠ xs.val := by
    rcases Nat.lt_or_ge (p / 2) xs.val with hx | hx
    · exact ⟨0, Or.inl rfl, fun j hj => by omega⟩
    · exact ⟨p / 2 + 1, Or.inr rfl, fun j hj => by omega⟩
  have hxv : ∀ j, j < p / 2 → (Fin.ofNat p (lo + j)).val = lo + j := by
    intro j hj; apply val_ofNat_lt; rcases hlo with h | h <;> omega
  -- the values v j = κ (lo + j) + μ
  obtain ⟨v, hv_def⟩ : ∃ v : Nat → Fin p, ∀ j, v j = κ * Fin.ofNat p (lo + j) + μ :=
    ⟨_, fun _ => rfl⟩
  have hv : ∀ j, v (j + 1) = v j + κ := by
    intro j
    rw [hv_def, hv_def, show lo + (j + 1) = (lo + j) + 1 by omega, ofNat_add, ofNat_one]
    grind
  have hx_mid : ∀ j, j < p / 2 → Fin.ofNat p (lo + j) ≠ mid p := by
    intro j hj he
    have := congrArg Fin.val he
    rw [hxv j hj, mid_val] at this
    rcases hlo with h | h <;> omega
  have hv_mid : ∀ j, j < p / 2 → v j ≠ mid p := by
    intro j hj he
    apply hlo_xs j hj
    rw [← hxv j hj]
    congr 1
    apply eqL hκ
    rw [hv_def] at he
    grind
  -- the sign of x is constant on the half, so the sign of v j is too
  have hsx : ∀ j, j < p / 2 → sgn (Fin.ofNat p (lo + j)) = sgn (Fin.ofNat p (lo + 0)) := by
    intro j hj
    rcases hlo with h | h
    · rw [sgn_of_lt (by rw [hxv j hj]; omega), sgn_of_lt (by rw [hxv 0 (by omega)]; omega)]
    · rw [sgn_of_le (by rw [hxv j hj]; omega), sgn_of_le (by rw [hxv 0 (by omega)]; omega)]
  have hsv : ∀ j, j < p / 2 → sgn (v j) = sgn (v 0) := by
    intro j hj
    have e1 := h _ (hx_mid j hj) (by rw [← hv_def]; exact hv_mid j hj)
    have e0 := h _ (hx_mid 0 (by omega)) (by rw [← hv_def]; exact hv_mid 0 (by omega))
    rw [← hv_def, hsx j hj] at e1
    rw [← hv_def] at e0
    exact eqL (sgn_nz _) (e1.trans e0.symm)
  -- so every v j lies in one half, away from m
  have hin : ∀ j, j < p / 2 → (if sgn (v 0) = 1 then p / 2 + 1 else 0) ≤ (v j).val ∧
      (v j).val + 1 ≤ (if sgn (v 0) = 1 then p / 2 + 1 else 0) + p / 2 := by
    intro j hj
    have hne : (v j).val ≠ p / 2 := fun he => hv_mid j hj (Fin.ext (by rw [he, mid_val]))
    have hlt := (v j).isLt
    by_cases h1 : sgn (v 0) = 1
    · rw [if_pos h1]
      have : p / 2 ≤ (v j).val := by
        apply Classical.byContradiction
        intro hc
        have e := sgn_of_lt (Nat.lt_of_not_le hc)
        rw [hsv j hj, h1] at e
        exact (Modulus.good (p := p)).neg_one_ne_one e.symm
      omega
    · rw [if_neg h1]
      have : (v j).val < p / 2 := by
        apply Classical.byContradiction
        intro hc
        exact h1 ((hsv j hj).symm.trans (sgn_of_le (Nat.le_of_not_lt hc)))
      omega
  rcases chain hκ (lo := if sgn (v 0) = 1 then p / 2 + 1 else 0) (by split <;> simp) v hv hin
    with h1 | h1
  · left
    apply Fin.ext
    rw [h1, one_val]
  · right
    rw [neg_one_eq]
    apply Fin.ext
    rw [h1, val_ofNat_lt (by omega)]

/-! ## Where μ · G is affine along a line -/

/-- μ · G at (x, y), where G = F - id is the fold's quadratic part. -/
def gμ (μ₁ μ₂ x y : Fin p) : Fin p := μ₁ * ((bsFold x y).1 - x) + μ₂ * ((bsFold x y).2 - y)

theorem gμ_eq (μ₁ μ₂ x y : Fin p) : gμ μ₁ μ₂ x y =
    μ₁ * (ctr x * ctr x - ctr y * ctr y) + μ₂ * (2 * (sgn x * sgn y) * ctr x * ctr y) := by
  unfold gμ; rw [bsFold_fst, bsFold_snd]; grind

/-- **Theorem J1 (⇒).**  If μ · G is affine along the line (x₀ + t a, y₀ + t b), then either
μ₂ = 0 and a² = b², or μ₁ = 0 and the line is an axis through the centre. -/
theorem affine_iff_of {μ₁ μ₂ x₀ y₀ a b : Fin p} (hμ : ¬(μ₁ = 0 ∧ μ₂ = 0))
    (hab : ¬(a = 0 ∧ b = 0))
    (h : AffAlong (fun t => gμ μ₁ μ₂ (x₀ + t * a) (y₀ + t * b))) :
    (μ₂ = 0 ∧ a * a = b * b) ∨ (μ₁ = 0 ∧ ((a = 0 ∧ x₀ = mid p) ∨ (b = 0 ∧ y₀ = mid p))) := by
  obtain ⟨α, β, h⟩ := h
  have hmain : ∀ t, μ₁ * ((ctr x₀ + t * a) * (ctr x₀ + t * a) -
      (ctr y₀ + t * b) * (ctr y₀ + t * b)) +
      μ₂ * (2 * (sgn (x₀ + t * a) * sgn (y₀ + t * b)) * (ctr x₀ + t * a) * (ctr y₀ + t * b)) =
      α + t * β := by
    intro t; have e := h t; dsimp only at e; rw [gμ_eq, ctr_add, ctr_add] at e; exact e
  generalize hX0 : ctr x₀ = X₀ at hmain
  generalize hY0 : ctr y₀ = Y₀ at hmain
  by_cases hμ₂ : μ₂ = 0
  · -- G₁ alone: its t² coefficient is a² - b²
    left
    refine ⟨hμ₂, ?_⟩
    have hμ₁ : μ₁ ≠ 0 := fun h1 => hμ ⟨h1, hμ₂⟩
    have hq := quad_affine (q₀ := μ₁ * (X₀ * X₀ - Y₀ * Y₀)) (q₁ := μ₁ * (2 * (X₀ * a - Y₀ * b)))
      (q₂ := μ₁ * (a * a - b * b)) (α := α) (β := β)
      (fun t => by have e := hmain t; rw [hμ₂] at e; grind)
    have := cancelL hμ₁ hq
    grind
  · right
    -- Q - P and Q + P, as quadratics in t; their product is Q² - P² = 0
    have hQP := quad_mul_zero
      (d₀ := (α - μ₁ * (X₀ * X₀ - Y₀ * Y₀)) - 2 * μ₂ * X₀ * Y₀)
      (d₁ := (β - 2 * μ₁ * (X₀ * a - Y₀ * b)) - 2 * μ₂ * (X₀ * b + Y₀ * a))
      (d₂ := -(μ₁ * (a * a - b * b)) - 2 * μ₂ * a * b)
      (e₀ := (α - μ₁ * (X₀ * X₀ - Y₀ * Y₀)) + 2 * μ₂ * X₀ * Y₀)
      (e₁ := (β - 2 * μ₁ * (X₀ * a - Y₀ * b)) + 2 * μ₂ * (X₀ * b + Y₀ * a))
      (e₂ := -(μ₁ * (a * a - b * b)) + 2 * μ₂ * a * b)
      (fun t => by
        have e := hmain t
        have hs1 := sgn_mul_self (x₀ + t * a)
        have hs2 := sgn_mul_self (y₀ + t * b)
        generalize sgn (x₀ + t * a) = s₁ at e hs1
        generalize sgn (y₀ + t * b) = s₂ at e hs2
        grind)
    -- so Q = ε P for one sign ε
    obtain ⟨ε, hε, hc₀, hc₁, hc₂⟩ : ∃ ε : Fin p, (ε = 1 ∨ ε = -1) ∧
        α - μ₁ * (X₀ * X₀ - Y₀ * Y₀) = ε * (2 * μ₂ * X₀ * Y₀) ∧
        β - 2 * μ₁ * (X₀ * a - Y₀ * b) = ε * (2 * μ₂ * (X₀ * b + Y₀ * a)) ∧
        -(μ₁ * (a * a - b * b)) = ε * (2 * μ₂ * a * b) := by
      rcases hQP with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
      · exact ⟨1, Or.inl rfl, by grind, by grind, by grind⟩
      · exact ⟨-1, Or.inr rfl, by grind, by grind, by grind⟩
    have hεne : ε ≠ 0 := by
      rcases hε with h | h <;> rw [h]
      · exact one_ne
      · exact neg_one_ne
    -- the sign product is ε wherever X and Y are nonzero
    have hsε : ∀ t, X₀ + t * a ≠ 0 → Y₀ + t * b ≠ 0 →
        sgn (x₀ + t * a) * sgn (y₀ + t * b) = ε := by
      intro t hXt hYt
      have e := hmain t
      generalize sgn (x₀ + t * a) * sgn (y₀ + t * b) = s at e ⊢
      have hP : 2 * μ₂ * (X₀ + t * a) * (Y₀ + t * b) ≠ 0 :=
        mulNZ (mulNZ (mulNZ two_ne hμ₂) hXt) hYt
      have hQ : α + t * β - μ₁ * ((X₀ + t * a) * (X₀ + t * a) - (Y₀ + t * b) * (Y₀ + t * b)) =
          ε * (2 * μ₂ * (X₀ + t * a) * (Y₀ + t * b)) :=
        calc α + t * β - μ₁ * ((X₀ + t * a) * (X₀ + t * a) - (Y₀ + t * b) * (Y₀ + t * b))
            = (α - μ₁ * (X₀ * X₀ - Y₀ * Y₀)) + t * (β - 2 * μ₁ * (X₀ * a - Y₀ * b)) +
              t * t * (-(μ₁ * (a * a - b * b))) := by grind
          _ = ε * (2 * μ₂ * X₀ * Y₀) + t * (ε * (2 * μ₂ * (X₀ * b + Y₀ * a))) +
              t * t * (ε * (2 * μ₂ * a * b)) := by rw [hc₀, hc₁, hc₂]
          _ = ε * (2 * μ₂ * (X₀ + t * a) * (Y₀ + t * b)) := by grind
      have e' : μ₂ * (2 * s * (X₀ + t * a) * (Y₀ + t * b)) =
          α + t * β - μ₁ * ((X₀ + t * a) * (X₀ + t * a) - (Y₀ + t * b) * (Y₀ + t * b)) := by
        rw [← e]; grind
      have : (2 * μ₂ * (X₀ + t * a) * (Y₀ + t * b)) * (s - ε) = 0 := by
        have e2 : (2 * μ₂ * (X₀ + t * a) * (Y₀ + t * b)) * (s - ε) =
            μ₂ * (2 * s * (X₀ + t * a) * (Y₀ + t * b)) -
              ε * (2 * μ₂ * (X₀ + t * a) * (Y₀ + t * b)) := by grind
        rw [e2, e', hQ]; grind
      have := cancelL hP this
      grind
    have hX : ∀ t, X₀ + t * a = ctr (x₀ + t * a) := fun t => by rw [ctr_add, hX0]
    have hY : ∀ t, Y₀ + t * b = ctr (y₀ + t * b) := fun t => by rw [ctr_add, hY0]
    by_cases ha : a = 0
    · have hb : b ≠ 0 := fun hb => hab ⟨ha, hb⟩
      by_cases hX₀ : X₀ = 0
      · -- the axis x = m; then μ₁ = 0 from the t² coefficients
        refine ⟨?_, Or.inl ⟨ha, ?_⟩⟩
        · rw [ha] at hc₂
          have : μ₁ * (b * b) = 0 := by grind
          rcases domL this with h | h
          · exact h
          · exact absurd (cancelL hb h) hb
        · rw [← ctr_eq_zero, hX0]; exact hX₀
      · -- off the axis: y = m + 1 and y = m - 1 give opposite signs
        exfalso
        obtain ⟨t₁, ht₁⟩ := solve hb (mid p + 1 - y₀)
        obtain ⟨t₂, ht₂⟩ := solve hb (mid p - 1 - y₀)
        have hy₁ : y₀ + t₁ * b = mid p + 1 := by grind
        have hy₂ : y₀ + t₂ * b = mid p - 1 := by grind
        have e₁ := hsε t₁ (by rw [ha]; grind) (by rw [hY, hy₁, ctr_def]; grind [one_ne])
        have e₂ := hsε t₂ (by rw [ha]; grind) (by rw [hY, hy₂, ctr_def]; grind [neg_one_ne])
        rw [hy₁, sgn_mid_add_one, ha] at e₁
        rw [hy₂, sgn_mid_sub_one, ha] at e₂
        have : 2 * ε = 0 := by grind
        exact hεne (cancelL two_ne this)
    · by_cases hb : b = 0
      · by_cases hY₀ : Y₀ = 0
        · refine ⟨?_, Or.inr ⟨hb, ?_⟩⟩
          · rw [hb] at hc₂
            have : μ₁ * (a * a) = 0 := by grind
            rcases domL this with h | h
            · exact h
            · exact absurd (cancelL ha h) ha
          · rw [← ctr_eq_zero, hY0]; exact hY₀
        · exfalso
          obtain ⟨t₁, ht₁⟩ := solve ha (mid p + 1 - x₀)
          obtain ⟨t₂, ht₂⟩ := solve ha (mid p - 1 - x₀)
          have hx₁ : x₀ + t₁ * a = mid p + 1 := by grind
          have hx₂ : x₀ + t₂ * a = mid p - 1 := by grind
          have e₁ := hsε t₁ (by rw [hX, hx₁, ctr_def]; grind [one_ne]) (by rw [hb]; grind)
          have e₂ := hsε t₂ (by rw [hX, hx₂, ctr_def]; grind [neg_one_ne]) (by rw [hb]; grind)
          rw [hx₁, sgn_mid_add_one, hb] at e₁
          rw [hx₂, sgn_mid_sub_one, hb] at e₂
          have : 2 * ε = 0 := by grind
          exact hεne (cancelL two_ne this)
      · -- a, b ≠ 0: the sign lemma gives b = ±a, then a b = 0 from the t² coefficients
        exfalso
        obtain ⟨δ, hδ⟩ := solve ha 1
        have hδ0 : δ ≠ 0 := fun h0 => one_ne (by rw [← hδ, h0]; grind)
        have hsl := sign_lemma (κ := δ * b) (μ := y₀ - δ * b * x₀) (ε := ε) (mulNZ hδ0 hb)
          (fun x hx hy => by
            have h1 : x₀ + δ * (x - x₀) * a = x :=
              calc x₀ + δ * (x - x₀) * a = x₀ + (a * δ) * (x - x₀) := by grind
                _ = x := by rw [hδ]; grind
            have h2 : y₀ + δ * (x - x₀) * b = δ * b * x + (y₀ - δ * b * x₀) := by grind
            have e := hsε (δ * (x - x₀))
              (by rw [hX, h1]; intro h0; exact hx (ctr_eq_zero.1 h0))
              (by rw [hY, h2]; intro h0; exact hy (ctr_eq_zero.1 h0))
            rw [h1, h2] at e
            exact e)
        have hab2 : a * a = b * b := by
          rcases hsl with h1 | h1
          · have : b = a := by grind
            rw [this]
          · have : b = -a := by grind
            rw [this]; grind
        have : ε * (2 * μ₂ * a * b) = 0 := by rw [← hc₂, hab2]; grind
        exact mulNZ hεne (mulNZ (mulNZ (mulNZ two_ne hμ₂) ha) hb) this

/-- **Theorem J1 (⇐).** -/
theorem affine_of {μ₁ μ₂ x₀ y₀ a b : Fin p}
    (h : (μ₂ = 0 ∧ a * a = b * b) ∨ (μ₁ = 0 ∧ ((a = 0 ∧ x₀ = mid p) ∨ (b = 0 ∧ y₀ = mid p)))) :
    AffAlong (fun t => gμ μ₁ μ₂ (x₀ + t * a) (y₀ + t * b)) := by
  rcases h with ⟨h2, hab⟩ | ⟨h1, ⟨ha, hx⟩ | ⟨hb, hy⟩⟩
  · refine ⟨μ₁ * (ctr x₀ * ctr x₀ - ctr y₀ * ctr y₀), μ₁ * (2 * (ctr x₀ * a - ctr y₀ * b)),
      fun t => ?_⟩
    dsimp only
    rw [gμ_eq, ctr_add, ctr_add, h2]
    grind
  · refine ⟨0, 0, fun t => ?_⟩
    dsimp only
    have : ctr (x₀ + t * a) = 0 := by rw [ctr_add, ha, hx, ctr_mid]; grind
    rw [gμ_eq, this, h1]; grind
  · refine ⟨0, 0, fun t => ?_⟩
    dsimp only
    have : ctr (y₀ + t * b) = 0 := by rw [ctr_add, hb, hy, ctr_mid]; grind
    rw [gμ_eq, this, h1]; grind

/-- **Theorem J1.**  For μ ≠ 0 and a line of direction (a, b) ≠ 0, μ · G is affine along the
line if and only if μ₂ = 0 and a² = b², or μ₁ = 0 and the line is the axis x = m or y = m. -/
theorem affine_iff {μ₁ μ₂ x₀ y₀ a b : Fin p} (hμ : ¬(μ₁ = 0 ∧ μ₂ = 0))
    (hab : ¬(a = 0 ∧ b = 0)) :
    AffAlong (fun t => gμ μ₁ μ₂ (x₀ + t * a) (y₀ + t * b)) ↔
      (μ₂ = 0 ∧ a * a = b * b) ∨ (μ₁ = 0 ∧ ((a = 0 ∧ x₀ = mid p) ∨ (b = 0 ∧ y₀ = mid p))) :=
  ⟨affine_iff_of hμ hab, affine_of⟩

/-- G itself (both coordinates) is affine along no line. -/
theorem G_not_affine {x₀ y₀ a b : Fin p} (hab : ¬(a = 0 ∧ b = 0))
    (h₁ : AffAlong (fun t => gμ 1 0 (x₀ + t * a) (y₀ + t * b)))
    (h₂ : AffAlong (fun t => gμ 0 1 (x₀ + t * a) (y₀ + t * b))) : False := by
  rcases affine_iff_of (fun h => one_ne h.1) hab h₁ with ⟨_, h⟩ | ⟨h, _⟩
  · rcases affine_iff_of (fun h => one_ne h.2) hab h₂ with ⟨h', _⟩ | ⟨_, ⟨ha, _⟩ | ⟨hb, _⟩⟩
    · exact one_ne h'
    · rw [ha] at h
      have : b * b = 0 := by grind
      exact hab ⟨ha, (domL this).elim id id⟩
    · rw [hb] at h
      have : a * a = 0 := by grind
      exact hab ⟨(domL this).elim id id, hb⟩
  · exact one_ne h

/-- A nonzero μ · G is affine on no plane. -/
theorem gμ_affine_plane {μ₁ μ₂ α β₁ β₂ : Fin p}
    (h : ∀ x y, gμ μ₁ μ₂ x y = α + β₁ * x + β₂ * y) : μ₁ = 0 ∧ μ₂ = 0 := by
  apply Classical.byContradiction
  intro hμ
  have hl : AffAlong (fun t => gμ μ₁ μ₂ (0 + t * 1) (0 + t * 2)) :=
    ⟨α, β₁ + 2 * β₂, fun t => by dsimp only; rw [h]; grind⟩
  rcases affine_iff_of hμ (fun h => one_ne h.1) hl with ⟨_, h1⟩ | ⟨_, ⟨h1, _⟩ | ⟨h1, _⟩⟩
  · apply three_ne (p := p)
    calc (3 : Fin p) = 2 * 2 - 1 * 1 := by grind
      _ = 0 := by rw [← h1]; grind
  · exact one_ne h1
  · exact two_ne h1

end MonsterHash.Shape
