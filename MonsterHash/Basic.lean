/-
MonsterHash formal development — shared basics.

Dependency-free: only the Lean 4 core library is used (no Mathlib).
Arithmetic modulo `p` is `Fin p`, whose `+ - *` are exactly Python's `(..) % p`.
-/

namespace MonsterHash

/-! ## Primes -/

/-- `n` is prime: at least 2, and its only divisors are 1 and itself. -/
def IsPrime (n : Nat) : Prop := 2 ≤ n ∧ ∀ d, d ∣ n → d = 1 ∨ d = n

/-- Euclid's lemma. -/
theorem IsPrime.dvd_mul {p a b : Nat} (hp : IsPrime p) (h : p ∣ a * b) : p ∣ a ∨ p ∣ b := by
  rcases hp.2 (Nat.gcd p a) (Nat.gcd_dvd_left p a) with hg | hg
  · exact Or.inr (Nat.Coprime.dvd_of_dvd_mul_left hg h)
  · exact Or.inl (hg ▸ Nat.gcd_dvd_right p a)

/-- Every `n ≥ 2` has a prime divisor. -/
theorem exists_prime_dvd : ∀ n, 2 ≤ n → ∃ q, IsPrime q ∧ q ∣ n := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro hn
    by_cases hpn : IsPrime n
    · exact ⟨n, hpn, Nat.dvd_refl n⟩
    · have : ∃ d, d ∣ n ∧ d ≠ 1 ∧ d ≠ n := by
        unfold IsPrime at hpn
        apply Classical.byContradiction
        intro hne
        apply hpn
        refine ⟨hn, fun d hd => ?_⟩
        apply Classical.byContradiction
        intro h2
        apply hne
        exact ⟨d, hd, fun h => h2 (Or.inl h), fun h => h2 (Or.inr h)⟩
      obtain ⟨d, hd, hd1, hdn⟩ := this
      have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd (by omega)
      have hdle : d ≤ n := Nat.le_of_dvd (by omega) hd
      obtain ⟨q, hq, hqd⟩ := ih d (by omega) (by omega)
      exact ⟨q, hq, Nat.dvd_trans hqd hd⟩

/-- A prime dividing a product of primes is one of them. -/
theorem prime_mem_of_dvd_prod {q : Nat} (hq : IsPrime q) :
    ∀ (qs : List Nat), (∀ r ∈ qs, IsPrime r) → q ∣ qs.foldr (· * ·) 1 → q ∈ qs
  | [], _, h => by
      simp only [List.foldr_nil, Nat.dvd_one] at h
      have := hq.1
      omega
  | r :: rs, hall, h => by
      simp only [List.foldr_cons] at h
      rcases hq.dvd_mul h with h1 | h1
      · have hr := hall r (List.mem_cons_self ..)
        rcases hr.2 q h1 with h2 | h2
        · have := hq.1; omega
        · exact h2 ▸ List.mem_cons_self ..
      · exact List.mem_cons_of_mem _
          (prime_mem_of_dvd_prod hq rs (fun r' h' => hall r' (List.mem_cons_of_mem _ h')) h1)

/-! ## `Fin p` as arithmetic modulo `p` -/

section FinMod
variable {p : Nat} [NeZero p]

theorem ofNat_add (a b : Nat) : Fin.ofNat p (a + b) = Fin.ofNat p a + Fin.ofNat p b := by
  apply Fin.ext; simp [Fin.val_ofNat, Fin.val_add, Nat.add_mod]

theorem ofNat_mul (a b : Nat) : Fin.ofNat p (a * b) = Fin.ofNat p a * Fin.ofNat p b := by
  apply Fin.ext; simp [Fin.val_ofNat, Fin.val_mul, Nat.mul_mod]

theorem ofNat_val (x : Fin p) : Fin.ofNat p x.val = x := by
  apply Fin.ext; simp

theorem ofNat_self : Fin.ofNat p p = 0 := by
  apply Fin.ext; simp

theorem ofNat_sub {a b : Nat} (h : b ≤ a) :
    Fin.ofNat p (a - b) = Fin.ofNat p a - Fin.ofNat p b := by
  have e : Fin.ofNat p a = Fin.ofNat p (a - b) + Fin.ofNat p b := by
    rw [← ofNat_add]; congr 1; omega
  rw [e]; grind

theorem ofNat_one : Fin.ofNat p 1 = 1 := rfl

theorem ofNat_two : Fin.ofNat p 2 = 2 := rfl

theorem pow_succ' (x : Fin p) (n : Nat) : x ^ (n + 1) = x ^ n * x :=
  Lean.Grind.Semiring.pow_succ x n

theorem pow_zero' (x : Fin p) : x ^ 0 = 1 := Lean.Grind.Semiring.pow_zero x

theorem pow_add' (x : Fin p) (m n : Nat) : x ^ (m + n) = x ^ m * x ^ n := by
  induction n with
  | zero => rw [Nat.add_zero, pow_zero']; grind
  | succ n ih => rw [← Nat.add_assoc, pow_succ', pow_succ', ih]; grind

theorem pow_mul' (x : Fin p) (m n : Nat) : x ^ (m * n) = (x ^ m) ^ n := by
  induction n with
  | zero => rw [Nat.mul_zero, pow_zero', pow_zero']
  | succ n ih => rw [Nat.mul_succ, pow_add', ih, pow_succ']

theorem mul_pow' (x y : Fin p) (n : Nat) : (x * y) ^ n = x ^ n * y ^ n := by
  induction n with
  | zero => rw [pow_zero', pow_zero', pow_zero']; grind
  | succ n ih => rw [pow_succ', pow_succ', pow_succ', ih]; grind

theorem one_pow' (n : Nat) : (1 : Fin p) ^ n = 1 := by
  induction n with
  | zero => exact pow_zero' 1
  | succ n ih => rw [pow_succ', ih]; grind

theorem neg_one_pow_odd (k : Nat) : (-1 : Fin p) ^ (2 * k + 1) = -1 := by
  rw [pow_succ', pow_mul']
  have : (-1 : Fin p) ^ 2 = 1 := by grind
  rw [this, one_pow']; grind

theorem ofNat_pow (a n : Nat) : Fin.ofNat p (a ^ n) = (Fin.ofNat p a) ^ n := by
  induction n with
  | zero => rw [Nat.pow_zero, pow_zero', ofNat_one]
  | succ n ih => rw [Nat.pow_succ, ofNat_mul, ih, pow_succ']

theorem eq_zero_of_val_dvd {x : Fin p} (h : p ∣ x.val) : x = 0 := by
  apply Fin.ext
  have := x.isLt
  have := Nat.eq_zero_of_dvd_of_lt h this
  simp [this]

/-- In `Fin p` with `p` prime there are no zero divisors. -/
theorem mul_eq_zero_of_prime (hp : IsPrime p) {x y : Fin p} (h : x * y = 0) :
    x = 0 ∨ y = 0 := by
  have hv : (x * y).val = 0 := by rw [h]; rfl
  rw [Fin.val_mul] at hv
  have hd : p ∣ x.val * y.val := Nat.dvd_of_mod_eq_zero hv
  rcases hp.dvd_mul hd with h1 | h1
  · exact Or.inl (eq_zero_of_val_dvd h1)
  · exact Or.inr (eq_zero_of_val_dvd h1)

theorem val_two_of_three_le (h : 3 ≤ p) : (2 : Fin p).val = 2 := by
  show 2 % p = 2
  exact Nat.mod_eq_of_lt (by omega)

theorem two_ne_zero_of_three_le (h : 3 ≤ p) : (2 : Fin p) ≠ 0 := by
  intro h2
  have h3 := congrArg Fin.val h2
  rw [val_two_of_three_le h] at h3
  simp at h3

theorem one_ne_neg_one_of_three_le (h : 3 ≤ p) : (1 : Fin p) ≠ -1 := by
  intro h1
  apply two_ne_zero_of_three_le h
  grind

end FinMod

end MonsterHash
