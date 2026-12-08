/-
Theorem H: the fold is at most 6-to-1 (δ_c, the fold's output-uniformity parameter).

    F(x, y) = ( |x-m|^2 - |y-m|^2 + x ,  2|x-m||y-m| + y )  mod p,   m = p // 2

For any modulus `p` with `Good p` (every prime p ≡ 3 mod 4, in particular
p = 2^61 - 1), every output of `bsFold` has at most 6 preimages
(`preimages_le_six`, `preimages_le_six_of_prime`, `monsterhash_fold_preimages`).
So a uniform input hits any one output with probability at most 6/p², and two
independent uniform inputs give the same output with probability at most 6/p².
The bound is attained: at p = 43 the output (38, 23) has 6 preimages
(`six_attained`).

Proof.  With X = x - m, Y = y - m, σ = sgn x · sgn y = ±1, e = F₁ - m and
d = F₂ - m, the equations are  e = X² - Y² + X  and  d = Y(2σX + 1).
* d ≠ 0, σ = 1.  Put w = 2X + 1, so d = Yw and w²(w² - 1 - 4e) = 4d².  If two
  solutions had w² ≠ w'², subtracting would give w² + w'² = 1 + 4e, hence
  (ww')² + (2d)² = 0: impossible, because -1 is not a square and d ≠ 0.
  So w = ±w₀, and w fixes the solution: at most 2.
* d ≠ 0, σ = -1.  Put w = 1 - 2X, so d = Yw and w is a root of the monic
  quartic w⁴ - 4w³ + (3 - 4e)w² - 4d²: at most 4.
* d = 0.  Either Y = 0 and X² + X = e (at most 2), or 2X = ±1 and
  Y² = X² + X - e (at most 2 for each of the two values of X).
Only σ = ±1 is used, never which quadrant a point lies in, so the count covers
every solution of either sign class's equations: a superset of the preimages.
At primes p ≡ 1 (mod 4) the bound fails (8 is reached), because -1 is then a
square and the first case breaks down.
-/
import MonsterHash.RightPairs
import MonsterHash.M61

namespace MonsterHash.Preimage
open MonsterHash MonsterHash.Fold MonsterHash.RightPairs

variable {p : Nat} [NeZero p]

/-! ## Root bound over any `Good` modulus

The argument of `Poly.lean`, for a general modulus instead of `2^61 - 1`. -/

/-- `gpeval [c₀, c₁, …, cₙ] t = c₀ + c₁ t + ⋯ + cₙ tⁿ` (Horner form). -/
def gpeval : List (Fin p) → Fin p → Fin p
  | [], _ => 0
  | c :: cs, t => c + t * gpeval cs t

/-- Divided difference at `r`: one coefficient fewer. -/
def gdd (r : Fin p) : List (Fin p) → List (Fin p)
  | [] => []
  | [_] => []
  | _ :: c' :: cs => gpeval (c' :: cs) r :: gdd r (c' :: cs)

theorem gdd_spec (r t : Fin p) : ∀ q : List (Fin p),
    gpeval q t - gpeval q r = (t - r) * gpeval (gdd r q) t
  | [] => by simp only [gpeval, gdd]; grind
  | [c] => by simp only [gpeval, gdd]; grind
  | c :: c' :: cs => by
    have ih := gdd_spec r t (c' :: cs)
    simp only [gpeval, gdd] at ih ⊢
    generalize gpeval cs t = Pt at *
    generalize gpeval cs r = Pr at *
    generalize gpeval (gdd r (c' :: cs)) t = D at *
    have e : c' + t * Pt = (c' + r * Pr) + (t - r) * D := by grind
    rw [e]
    grind

theorem gdd_length (r : Fin p) : ∀ q : List (Fin p), (gdd r q).length = q.length - 1
  | [] => rfl
  | [_] => rfl
  | _ :: c' :: cs => by
    simp only [gdd, List.length_cons]
    rw [gdd_length r (c' :: cs)]
    simp

theorem allzero_of_gdd (r : Fin p) : ∀ q : List (Fin p), gpeval q r = 0 →
    (∀ x ∈ gdd r q, x = 0) → ∀ x ∈ q, x = 0
  | [], _, _ => by simp
  | [c], h, _ => by
    simp only [gpeval] at h
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx; grind
  | c :: c' :: cs, h, hd => by
    simp only [gdd, List.mem_cons] at hd
    have h1 : gpeval (c' :: cs) r = 0 := hd _ (Or.inl rfl)
    have h2 := allzero_of_gdd r (c' :: cs) h1 (fun x hx => hd x (Or.inr hx))
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · simp only [gpeval] at h h1
      grind
    · exact h2 x hx

/-- As many distinct roots as coefficients forces every coefficient to vanish. -/
theorem allzero_of_groots (hp : Good p) : ∀ (n : Nat) (q : List (Fin p)), q.length = n →
    ∀ l : List (Fin p), l.Nodup → (∀ t ∈ l, gpeval q t = 0) → q.length ≤ l.length →
    ∀ x ∈ q, x = 0
  | 0, q, hn, _, _, _, _ => by
    intro x hx
    have := List.length_pos_of_mem hx
    omega
  | n + 1, q, hn, l, hl, hroot, hlen => by
    match l, hl, hroot, hlen with
    | [], _, _, hlen => simp only [List.length_nil] at hlen; omega
    | r :: l', hl, hroot, hlen =>
      have hr : gpeval q r = 0 := hroot r (by simp)
      have hnd := (List.nodup_cons.1 hl)
      apply allzero_of_gdd r q hr
      apply allzero_of_groots hp n (gdd r q) (by rw [gdd_length]; omega) l' hnd.2
      · intro t ht
        have hq : gpeval q t = 0 := hroot t (by simp [ht])
        have hs := gdd_spec r t q
        have htr : t - r ≠ 0 := by
          intro h0
          apply hnd.1
          have : t = r := by grind
          rw [← this]; exact ht
        rw [hq, hr] at hs
        have h0 : (t - r) * gpeval (gdd r q) t = 0 := by grind
        exact hp.cancel htr h0
      · rw [gdd_length]; simp at hlen; omega

/-- **Root bound.** A polynomial with `n` coefficients, not all zero, has at most
`n - 1` roots. -/
theorem groots_le (hp : Good p) {q : List (Fin p)} (hq : ∃ x ∈ q, x ≠ 0) :
    AtMost (fun t => gpeval q t = 0) (q.length - 1) := by
  intro l hl hall
  apply Classical.byContradiction
  intro hlt
  obtain ⟨x, hx, hx0⟩ := hq
  exact hx0 (allzero_of_groots hp q.length q rfl l hl hall (by omega) x hx)

theorem one_ne_zero' (hp : Good p) : (1 : Fin p) ≠ 0 :=
  one_ne_zero_of_two_le (by have := hp.three_le; omega)

theorem monic_quadratic_roots (hp : Good p) (c₀ c₁ : Fin p) :
    AtMost (fun t : Fin p => c₀ + t * (c₁ + t) = 0) 2 := by
  have := groots_le hp (q := [c₀, c₁, 1]) ⟨1, by simp, one_ne_zero' hp⟩
  exact this.mono (fun t ht => by simp only [gpeval]; grind)

theorem monic_quartic_roots (hp : Good p) (c₀ c₁ c₂ c₃ : Fin p) :
    AtMost (fun t : Fin p => c₀ + t * (c₁ + t * (c₂ + t * (c₃ + t))) = 0) 4 := by
  have := groots_le hp (q := [c₀, c₁, c₂, c₃, 1]) ⟨1, by simp, one_ne_zero' hp⟩
  exact this.mono (fun t ht => by simp only [gpeval]; grind)

/-! ## Counting helpers -/

/-- Split on a condition: the two parts' bounds add. -/
theorem atMost_split {α : Type} {P : α → Prop} (Q : α → Prop) {a b : Nat}
    (h1 : AtMost (fun x => P x ∧ Q x) a) (h2 : AtMost (fun x => P x ∧ ¬Q x) b) :
    AtMost P (a + b) := by
  classical
  intro L hL hall
  rw [length_split L (fun x => decide (Q x))]
  have e1 := h1 (L.filter (fun x => decide (Q x))) (hL.sublist List.filter_sublist) (by
    intro x hx; rw [List.mem_filter] at hx; exact ⟨hall x hx.1, of_decide_eq_true hx.2⟩)
  have e2 := h2 (L.filter (fun x => !decide (Q x))) (hL.sublist List.filter_sublist) (by
    intro x hx; rw [List.mem_filter] at hx; exact ⟨hall x hx.1, by simpa using hx.2⟩)
  omega

/-- A union's bound is at most the sum of the parts' bounds. -/
theorem atMost_or {α : Type} {P Q : α → Prop} {a b : Nat} (hP : AtMost P a)
    (hQ : AtMost Q b) : AtMost (fun x => P x ∨ Q x) (a + b) :=
  atMost_split P (hP.mono (fun _ hx => hx.2)) (hQ.mono (fun _ hx => hx.1.resolve_left hx.2))

theorem atMost_one_of_unique {α : Type} {P : α → Prop} (h : ∀ x y, P x → P y → x = y) :
    AtMost P 1 :=
  fun _ hl hall => length_le_one hl (fun x hx y hy => h x y (hall x hx) (hall y hy))

/-! ## The fold's equations on one sign class -/

/-- The fold's equations in centred coordinates `q = (X, Y)`, for the sign
product `σ`, with `e = F₁ - m` and `d = F₂ - m`. -/
def Sys (σ e d : Fin p) (q : Fin p × Fin p) : Prop :=
  q.1 * q.1 - q.2 * q.2 + q.1 = e ∧ 2 * σ * q.1 * q.2 + q.2 = d

/-- Same signs: `w = 2X + 1` satisfies `w²(w² - 1 - 4e) = 4d²`. -/
theorem same_key {e d : Fin p} {q : Fin p × Fin p} (h : Sys 1 e d q) :
    (2 * q.1 + 1) * (2 * q.1 + 1) * ((2 * q.1 + 1) * (2 * q.1 + 1) - 1 - 4 * e) =
      4 * (d * d) := by
  obtain ⟨h1, h2⟩ := h
  generalize q.1 = X at *
  generalize q.2 = Y at *
  subst h1 h2
  grind

/-- Same signs, `d ≠ 0`: all solutions share `w²`.  Otherwise `(ww')² + (2d)² = 0`,
which `Good` rules out. -/
theorem same_sq_eq (hp : Good p) {e d : Fin p} (hd : d ≠ 0) {q q' : Fin p × Fin p}
    (h : Sys 1 e d q) (h' : Sys 1 e d q') :
    (2 * q.1 + 1) * (2 * q.1 + 1) = (2 * q'.1 + 1) * (2 * q'.1 + 1) := by
  have k := same_key h
  have k' := same_key h'
  generalize 2 * q.1 + 1 = w at k ⊢
  generalize 2 * q'.1 + 1 = w' at k' ⊢
  apply Classical.byContradiction
  intro hne
  have hsum : w * w + w' * w' = 1 + 4 * e := by
    have h0 : (w * w - w' * w') * (w * w + w' * w' - (1 + 4 * e)) = 0 := by grind
    have := hp.cancel (sub_ne_zero_of_ne hne) h0
    grind
  have hsq : (w * w') * (w * w') + (2 * d) * (2 * d) = 0 := by
    have k2 : w * w * (-(w' * w')) = 4 * (d * d) := by
      rw [show -(w' * w') = w * w - 1 - 4 * e by grind]
      exact k
    grind
  have h2d := (hp.sumsq _ _ hsq).2
  exact hd (hp.eq_of_two_mul (by rw [h2d]; grind))

/-- Same signs, `d ≠ 0`: at most 2 solutions. -/
theorem same_sign_le_two (hp : Good p) {e d : Fin p} (hd : d ≠ 0) :
    AtMost (Sys 1 e d) 2 := by
  classical
  by_cases hex : ∃ q₀, Sys 1 e d q₀
  · obtain ⟨q₀, h₀⟩ := hex
    apply AtMost.of_inj (fun q : Fin p × Fin p => 2 * q.1 + 1)
      (Q := fun w => w = 2 * q₀.1 + 1 ∨ w = -(2 * q₀.1 + 1))
    · intro l hl hall
      apply length_le_two hl
      intro x hx y hy z hz
      rcases hall x hx with rfl | rfl <;> rcases hall y hy with rfl | rfl <;>
        rcases hall z hz with rfl | rfl <;> simp
    · intro q hq
      have k := same_sq_eq hp hd hq h₀
      show 2 * q.1 + 1 = 2 * q₀.1 + 1 ∨ 2 * q.1 + 1 = -(2 * q₀.1 + 1)
      generalize 2 * q.1 + 1 = w at k ⊢
      generalize 2 * q₀.1 + 1 = w₀ at k ⊢
      have h0 : (w - w₀) * (w + w₀) = 0 := by grind
      rcases hp.dom _ _ h0 with h | h
      · left; grind
      · right; grind
    · intro q q' hq hq' hw
      have hw' : 2 * q.1 + 1 = 2 * q'.1 + 1 := hw
      have hx : q.1 = q'.1 := hp.eq_of_two_mul (by grind)
      have hy1 : q.2 * (2 * q.1 + 1) = d := by obtain ⟨_, h2⟩ := hq; grind
      have hy2 : q'.2 * (2 * q.1 + 1) = d := by obtain ⟨_, h2⟩ := hq'; rw [hx]; grind
      have hw0 : 2 * q.1 + 1 ≠ 0 := by
        intro h0; rw [h0] at hy1; apply hd; grind
      exact Prod.ext hx (hp.eq_of_mul_left hw0 (by grind))
  · intro l _ hall
    match l, hall with
    | [], _ => simp
    | q :: _, hall => exact absurd ⟨q, hall q (by simp)⟩ hex

/-- Opposite signs: `w = 1 - 2X` is a root of `w⁴ - 4w³ + (3 - 4e)w² - 4d²`. -/
theorem opp_key {e d : Fin p} {q : Fin p × Fin p} (h : Sys (-1) e d q) :
    -(4 * (d * d)) + (1 - 2 * q.1) * (0 + (1 - 2 * q.1) * ((3 - 4 * e) +
      (1 - 2 * q.1) * (-4 + (1 - 2 * q.1)))) = 0 := by
  obtain ⟨h1, h2⟩ := h
  generalize q.1 = X at *
  generalize q.2 = Y at *
  subst h1 h2
  grind

/-- Opposite signs, `d ≠ 0`: at most 4 solutions. -/
theorem opp_sign_le_four (hp : Good p) {e d : Fin p} (hd : d ≠ 0) :
    AtMost (Sys (-1) e d) 4 := by
  apply AtMost.of_inj (fun q : Fin p × Fin p => 1 - 2 * q.1)
    (monic_quartic_roots hp (-(4 * (d * d))) 0 (3 - 4 * e) (-4))
  · intro q hq; exact opp_key hq
  · intro q q' hq hq' hw
    have hw' : 1 - 2 * q.1 = 1 - 2 * q'.1 := hw
    have hx : q.1 = q'.1 := hp.eq_of_two_mul (by grind)
    have hy1 : q.2 * (1 - 2 * q.1) = d := by obtain ⟨_, h2⟩ := hq; grind
    have hy2 : q'.2 * (1 - 2 * q.1) = d := by obtain ⟨_, h2⟩ := hq'; rw [hx]; grind
    have hw0 : 1 - 2 * q.1 ≠ 0 := by
      intro h0; rw [h0] at hy1; apply hd; grind
    exact Prod.ext hx (hp.eq_of_mul_left hw0 (by grind))

/-- `d = 0`: both sign classes together have at most 6 solutions. -/
theorem zero_d_le_six (hp : Good p) (e : Fin p) :
    AtMost (fun q : Fin p × Fin p => Sys 1 e 0 q ∨ Sys (-1) e 0 q) 6 := by
  refine (atMost_split (fun q : Fin p × Fin p => q.2 = 0) (a := 2) (b := 2 * 2) ?_ ?_).le
    (by omega)
  · -- `Y = 0`: `X` is a root of `X² + X - e`, and fixes the point.
    show AtMost (fun q : Fin p × Fin p => (Sys 1 e 0 q ∨ Sys (-1) e 0 q) ∧ q.2 = 0) 2
    apply AtMost.of_inj (fun q : Fin p × Fin p => q.1) (monic_quadratic_roots hp (-e) 1)
    · intro q hq
      obtain ⟨hs, hy⟩ := hq
      have h1 : q.1 * q.1 - q.2 * q.2 + q.1 = e := by rcases hs with hs | hs <;> exact hs.1
      rw [hy] at h1
      show -e + q.1 * (1 + q.1) = 0
      grind
    · intro q q' hq hq' h
      exact Prod.ext h (hq.2.trans hq'.2.symm)
  · -- `Y ≠ 0`: `2X = ±1`, and then `Y² = X² + X - e`.
    show AtMost (fun q : Fin p × Fin p => (Sys 1 e 0 q ∨ Sys (-1) e 0 q) ∧ ¬q.2 = 0) (2 * 2)
    apply AtMost.fiber (fun q : Fin p × Fin p => q.1)
      (Q := fun X : Fin p => 2 * X + 1 = 0 ∨ 1 - 2 * X = 0)
    · exact atMost_or (atMost_one_of_unique (fun x y hx hy => hp.eq_of_two_mul (by grind)))
        (atMost_one_of_unique (fun x y hx hy => hp.eq_of_two_mul (by grind)))
    · intro q hq
      obtain ⟨hs, hy⟩ := hq
      rcases hs with ⟨_, h2⟩ | ⟨_, h2⟩
      · left
        have h0 : q.2 * (2 * q.1 + 1) = 0 := by grind
        exact (hp.dom _ _ h0).resolve_left hy
      · right
        have h0 : q.2 * (1 - 2 * q.1) = 0 := by grind
        exact (hp.dom _ _ h0).resolve_left hy
    · intro X₀
      apply AtMost.of_inj (fun q : Fin p × Fin p => q.2)
        (monic_quadratic_roots hp (-(X₀ * X₀ + X₀ - e)) 0)
      · intro q hq
        obtain ⟨⟨hs, _⟩, hx⟩ := hq
        have hx' : q.1 = X₀ := hx
        have h1 : q.1 * q.1 - q.2 * q.2 + q.1 = e := by rcases hs with hs | hs <;> exact hs.1
        rw [hx'] at h1
        show -(X₀ * X₀ + X₀ - e) + q.2 * (0 + q.2) = 0
        grind
      · intro q q' hq hq' h
        have e1 : q.1 = X₀ := hq.2
        have e2 : q'.1 = X₀ := hq'.2
        exact Prod.ext (e1.trans e2.symm) h

/-! ## Theorem H -/

/-- **Theorem H.** For any `Good` modulus, every output of the fold has at most 6
preimages. -/
theorem preimages_le_six (hp : Good p) (o : Fin p × Fin p) :
    AtMost (fun z : Fin p × Fin p => bsFold z.1 z.2 = o) 6 := by
  have hS : AtMost (fun q => Sys 1 (o.1 - Fin.ofNat p (p / 2)) (o.2 - Fin.ofNat p (p / 2)) q ∨
      Sys (-1) (o.1 - Fin.ofNat p (p / 2)) (o.2 - Fin.ofNat p (p / 2)) q) 6 := by
    by_cases hd : o.2 - Fin.ofNat p (p / 2) = 0
    · rw [hd]; exact zero_d_le_six hp _
    · exact (atMost_or (same_sign_le_two hp hd) (opp_sign_le_four hp hd)).le (by omega)
  apply AtMost.of_inj (fun z : Fin p × Fin p => (ctr z.1, ctr z.2)) hS
  · intro z hz
    have h1 := bsFold_fst z.1 z.2
    have h2 := bsFold_snd z.1 z.2
    rw [hz] at h1 h2
    have hx : ctr z.1 = z.1 - Fin.ofNat p (p / 2) := rfl
    have hy : ctr z.2 = z.2 - Fin.ofNat p (p / 2) := rfl
    rcases sig_cases z with hs | hs <;> simp only [sig] at hs <;> rw [hs] at h2
    · left; exact ⟨by grind, by grind⟩
    · right; exact ⟨by grind, by grind⟩
  · intro z z' _ _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (ctr_inj h.1) (ctr_inj h.2)

/-- **Theorem H for every prime `p ≡ 3 (mod 4)`.** -/
theorem preimages_le_six_of_prime (hpr : IsPrime p) (h4 : p % 4 = 3) (o : Fin p × Fin p) :
    AtMost (fun z : Fin p × Fin p => bsFold z.1 z.2 = o) 6 :=
  preimages_le_six (good_of_prime hpr h4) o

/-- **Theorem H for MonsterHash's modulus `2^61 - 1`.** -/
theorem monsterhash_fold_preimages (o : Fin P61 × Fin P61) :
    AtMost (fun z : Fin P61 × Fin P61 => bsFold z.1 z.2 = o) 6 :=
  preimages_le_six P61_good o

/-- **The bound is attained.**  `43` is a prime `≡ 3 (mod 4)`, and the output
`(38, 23)` has these 6 distinct preimages. -/
theorem six_attained : Good 43 ∧ ∃ L : List (Fin 43 × Fin 43), L.Nodup ∧ L.length = 6 ∧
    ∀ z ∈ L, bsFold z.1 z.2 = (38, 23) := by
  refine ⟨good_of_prime (isPrime_of_check (by decide +kernel)) (by decide), ?_⟩
  exact ⟨[(2, 7), (7, 27), (15, 41), (24, 12), (38, 4), (39, 35)], by decide +kernel, rfl,
    by decide +kernel⟩

end MonsterHash.Preimage
