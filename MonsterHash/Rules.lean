/-
The steps of a count, one lemma each.  `k` is the lower index: the fold reading
`zs U (k+1)` has neighbours `zs U k` and `zs U (k+2)`.  Coordinates: `2k` is `X U k`,
`2k+1` is `Y U k`.
-/
import MonsterHash.Know

namespace MonsterHash.Rules
open MonsterHash MonsterHash.Fold MonsterHash.Round MonsterHash.Shortcut MonsterHash.TwoRounds
  MonsterHash.RightPairs MonsterHash.CrossMix MonsterHash.Poly MonsterHash.Know

set_option linter.unusedSectionVars false

variable {p : Nat} [NeZero p] [Modulus p]
local notation "F" => Fin p

/-! ## Helpers -/

theorem ctr_injective : ∀ a b : F, ctr a = ctr b → a = b := fun _ _ h => ctr_inj h

theorem pm2_atMost :
    AtMost (fun s : F × F => (s.1 = 1 ∨ s.1 = -1) ∧ (s.2 = 1 ∨ s.2 = -1)) 4 :=
  AtMost.pair (fun s => s.1) (fun s => s.2) sgn_atMost sgn_atMost (fun _ h => h)
    (fun x y _ _ e1 e2 => Prod.ext e1 e2)

theorem pm3_atMost :
    AtMost (fun s : F × F × F => (s.1 = 1 ∨ s.1 = -1) ∧ (s.2.1 = 1 ∨ s.2.1 = -1) ∧
      (s.2.2 = 1 ∨ s.2.2 = -1)) 8 :=
  AtMost.pair (fun s => s.1) (fun s => s.2) sgn_atMost pm2_atMost (fun _ h => ⟨h.1, h.2⟩)
    (fun x y _ _ e1 e2 => Prod.ext e1 e2)

theorem sgn_pm (x : F) : sgn x = 1 ∨ sgn x = -1 := sgn_cases x

theorem sig_pm (x y : F) : sgn x * sgn y = 1 ∨ sgn x * sgn y = -1 := by
  rcases sgn_cases x with h | h <;> rcases sgn_cases y with h' | h' <;> rw [h, h'] <;> grind


theorem ctr_add_m (x : F) : x = ctr x + Fin.ofNat p (p / 2) := by unfold ctr; grind

theorem unit_atMost : AtMost (fun _ : Unit => True) 1 := by
  intro l hl _
  apply length_le_one hl
  intro x _ y _; rfl

theorem sig_sq (x y : F) : (sgn x * sgn y) * (sgn x * sgn y) = 1 := by
  rcases sig_pm x y with h | h <;> rw [h] <;> grind

/-- `4·s₁·s₂·v ≠ 0` for signs `s₁, s₂` and `v ≠ 0`. -/
theorem four_ss_ne {s₁ s₂ v : F} (h1 : s₁ * s₁ = 1) (h2 : s₂ * s₂ = 1) (hv : v ≠ 0) :
    4 * s₁ * s₂ * v ≠ 0 := by
  intro h
  apply hv
  have : 4 * v = 0 := by
    have e : 4 * v = (s₁ * s₁) * (s₂ * s₂) * (4 * v) := by rw [h1, h2]; grind
    rw [e]; grind
  exact (Modulus.good (p := p)).cancel Modulus.four_ne_zero this

theorem two_s_ne {s v : F} (h1 : s * s = 1) (hv : v ≠ 0) : 2 * s * v ≠ 0 := by
  intro h
  apply hv
  have : 2 * v = 0 := by
    have e : 2 * v = (s * s) * (2 * v) := by rw [h1]; grind
    rw [e]; grind
  exact (Modulus.good (p := p)).cancel (Modulus.good (p := p)).two_ne_zero this

/-- Fibre count from a polynomial: on each class (at most `c` of them) the new coordinate's
centred value is a root of a fixed nonzero polynomial with `d + 1` coefficients. -/
theorem fib_poly {P : St p → Prop} {S : List Nat} {n c d : Nat} {β : Type} (cls : St p → β)
    {Q : β → Prop} (hQ : AtMost Q c) (hcls : ∀ U, P U → Q (cls U)) (coef : St p → List F)
    (hcoef : ∀ U U', P U → P U' → S.map (W U) = S.map (W U') → cls U = cls U' → coef U = coef U')
    (hne : ∀ U, P U → ∃ x ∈ coef U, x ≠ 0) (hlen : ∀ U, P U → (coef U).length = d + 1)
    (hroot : ∀ U, P U → peval (coef U) (ctr (W U n)) = 0) : Fib P S n (c * d) := by
  intro l
  have hb : AtMost (fun t => ∃ s, Q s ∧ ∃ U, P U ∧ S.map (W U) = l ∧ cls U = s ∧ W U n = t)
      (c * d) := by
    apply AtMost.bUnion hQ
    intro s _ L hL hall
    match L, hL, hall with
    | [], _, _ => simp
    | t₀ :: rest, hL, hall =>
      obtain ⟨U₀, hU₀, hl₀, hs₀, _⟩ := hall t₀ (by simp)
      have hr := roots_le (hne U₀ hU₀)
      rw [hlen U₀ hU₀, Nat.add_sub_cancel] at hr
      apply AtMost.of_inj ctr hr _ (fun a b _ _ e => ctr_injective a b e) _ hL hall
      intro t ⟨U, hU, hl, hs, ht⟩
      rw [← ht, ← hcoef U U₀ hU hU₀ (hl.trans hl₀.symm) (hs.trans hs₀.symm)]
      exact hroot U hU
  exact hb.mono (fun t ⟨U, hU, hl, ht⟩ => ⟨cls U, hcls U hU, U, hU, hl, rfl, ht⟩)

/-! ## Determined coordinates -/

section
variable {P : St p → Prop} {S : List Nat}

theorem fwdX (k : Nat) (hk : k ≤ 3) (h0 : 2 * k ∈ S) (h1 : 2 * (k + 1) ∈ S)
    (h2 : 2 * (k + 1) + 1 ∈ S) : Fib P S (2 * (k + 2)) 1 := by
  apply fib_one
  intro U U' _ _ e
  have e0 := det h0 e
  have e1 := det h1 e
  have e2 := det h2 e
  rw [W_even, W_even] at e0 e1 ⊢
  rw [W_odd, W_odd] at e2
  rw [X_rel U k hk, X_rel U' k hk, e0, e1, e2]

theorem fwdY (k : Nat) (hk : k ≤ 3) (h0 : 2 * k + 1 ∈ S) (h1 : 2 * (k + 1) ∈ S)
    (h2 : 2 * (k + 1) + 1 ∈ S) : Fib P S (2 * (k + 2) + 1) 1 := by
  apply fib_one
  intro U U' _ _ e
  have e0 := det h0 e
  have e1 := det h1 e
  have e2 := det h2 e
  rw [W_even, W_even] at e1
  rw [W_odd, W_odd] at e0 e2 ⊢
  rw [Y_rel U k hk, Y_rel U' k hk, e0, e1, e2]

theorem bwdX (k : Nat) (hk : k ≤ 3) (h0 : 2 * (k + 2) ∈ S) (h1 : 2 * (k + 1) ∈ S)
    (h2 : 2 * (k + 1) + 1 ∈ S) : Fib P S (2 * k) 1 := by
  apply fib_one
  intro U U' _ _ e
  have e0 := det h0 e
  have e1 := det h1 e
  have e2 := det h2 e
  rw [W_even, W_even] at e0 e1 ⊢
  rw [W_odd, W_odd] at e2
  rw [X_rel U k hk, X_rel U' k hk, e1, e2] at e0
  grind

theorem bwdY (k : Nat) (hk : k ≤ 3) (h0 : 2 * (k + 2) + 1 ∈ S) (h1 : 2 * (k + 1) ∈ S)
    (h2 : 2 * (k + 1) + 1 ∈ S) : Fib P S (2 * k + 1) 1 := by
  apply fib_one
  intro U U' _ _ e
  have e0 := det h0 e
  have e1 := det h1 e
  have e2 := det h2 e
  rw [W_even, W_even] at e1
  rw [W_odd, W_odd] at e0 e2 ⊢
  rw [Y_rel U k hk, Y_rel U' k hk, e1, e2] at e0
  grind

/-- A coordinate that is constant on `P` (a mirror line). -/
theorem const (n : Nat) (h : ∀ U U', P U → P U' → W U n = W U' n) : Fib P S n 1 :=
  fib_one (fun U U' hU hU' _ => h U U' hU hU')

/-! ## Two-valued steps -/

/-- `F₂` along a row `y ≠ m`: the side of `m` fixes `x`. -/
theorem rowF2 (k : Nat) (hk : k ≤ 3) (h0 : 2 * k + 1 ∈ S) (h2 : 2 * (k + 2) + 1 ∈ S)
    (h1 : 2 * (k + 1) + 1 ∈ S) (hnz : ∀ U, P U → ctr (Y U (k + 1)) ≠ 0) :
    Fib P S (2 * (k + 1)) 2 := by
  apply fib_bit sgn sgn_atMost (fun U _ => sgn_cases _)
  intro U U' hU _ e hs
  have e0 := det h0 e
  have e1 := det h1 e
  have e2 := det h2 e
  rw [W_odd, W_odd] at e0 e1 e2
  rw [W_even, W_even] at hs ⊢
  rw [Y_rel U k hk, Y_rel U' k hk, e0, e1] at e2
  have hF : (bsFold (X U (k + 1)) (Y U' (k + 1))).2 = (bsFold (X U' (k + 1)) (Y U' (k + 1))).2 := by
    grind
  exact fold_snd_side_inj (by rw [← e1]; exact hnz U hU) hs hF


/-- `F₁` along a row: `x` is a root of a monic quadratic. -/
theorem rowF1 (k : Nat) (hk : k ≤ 3) (h0 : 2 * k ∈ S) (h2 : 2 * (k + 2) ∈ S)
    (h1 : 2 * (k + 1) + 1 ∈ S) : Fib P S (2 * (k + 1)) (1 * 2) :=
  fib_poly (P := P) (S := S) (n := 2 * (k + 1)) (d := 2) (fun _ => ()) unit_atMost
    (fun _ _ => trivial)
    (fun U => [X U k - X U (k + 2) + Fin.ofNat p (p / 2) - ctr (Y U (k + 1)) * ctr (Y U (k + 1)), 1, 1])
    (by
      intro U U' _ _ e _
      have e0 := det h0 e
      have e1 := det h1 e
      have e2 := det h2 e
      rw [W_even, W_even] at e0 e2
      rw [W_odd, W_odd] at e1
      rw [e0, e1, e2])
    (fun _ _ => ⟨1, by simp, Modulus.one_ne_zero⟩) (fun _ _ => rfl)
    (by
      intro U _
      have r := X_rel U k hk
      rw [bsFold_fst] at r
      rw [W_even]
      simp only [peval]
      have hx := ctr_add_m (X U (k + 1))
      generalize ctr (X U (k + 1)) = u at *
      generalize ctr (Y U (k + 1)) = v at *
      generalize X U (k + 1) = x at *
      generalize Fin.ofNat p (p / 2) = m at *
      grind)

/-- `F₁` along a column: `(y - m)²` is fixed. -/
theorem colF1 (k : Nat) (hk : k ≤ 3) (h0 : 2 * k ∈ S) (h2 : 2 * (k + 2) ∈ S)
    (h1 : 2 * (k + 1) ∈ S) : Fib P S (2 * (k + 1) + 1) (1 * 2) :=
  fib_poly (P := P) (S := S) (n := 2 * (k + 1) + 1) (d := 2) (fun _ => ()) unit_atMost
    (fun _ _ => trivial)
    (fun U => [X U (k + 2) - X U k - ctr (X U (k + 1)) * ctr (X U (k + 1)) - X U (k + 1), 0, 1])
    (by
      intro U U' _ _ e _
      have e0 := det h0 e
      have e1 := det h1 e
      have e2 := det h2 e
      rw [W_even, W_even] at e0 e1 e2
      rw [e0, e1, e2])
    (fun _ _ => ⟨1, by simp, Modulus.one_ne_zero⟩) (fun _ _ => rfl)
    (by
      intro U _
      have r := X_rel U k hk
      rw [bsFold_fst] at r
      rw [W_odd]
      simp only [peval]
      generalize ctr (X U (k + 1)) = u at *
      generalize ctr (Y U (k + 1)) = v at *
      generalize X U (k + 1) = x at *
      generalize X U (k + 2) = x2 at *
      generalize X U k = x0 at *
      grind)

end

end MonsterHash.Rules
