/-
`2^127 - 1` is prime, checked by the Lean kernel, so Theorems B and H, and the exact
first-word linear distribution, hold for it as they do for `2^61 - 1`.

Lucas–Pocklington certificate, as in `M61.lean`, with exponents up to `2^128`:
    n - 1 = 2 · 3³ · 7² · 19 · 43 · 73 · 127 · 337 · 5419 · 92737 · 649657 · 77158673929
and witness `a = 43`.  The five factors above 2000 carry their own certificates,
down to factors small enough for trial division.  Everything is evaluated by
`decide +kernel` (kernel reduction, GMP-backed `Nat`), not `native_decide`.

What does not transfer automatically: Theorems A and C–G are stated for the round over
`2^61 - 1` (61-bit words, its rotation, its test vectors).  Their proofs use nothing
special about 61, but they would have to be restated over a general modulus.
-/
import MonsterHash.M61
import MonsterHash.Preimage
import MonsterHash.LinearFold

namespace MonsterHash
open Fold

/-- Modular exponentiation for exponents below `2^128`. -/
def powMod128 (b e m : Nat) : Nat := powModAux 128 (b % m) e m (1 % m)

theorem powMod128_spec {m : Nat} [NeZero m] (b e : Nat) (he : e < 2 ^ 128) :
    Fin.ofNat m (powMod128 b e m) = Fin.ofNat m (b ^ e) := by
  unfold powMod128
  rw [powModAux_spec 128 _ _ _ he, ofNat_mod, ofNat_mod, ofNat_one, ofNat_pow]
  grind

/-- **Lucas–Pocklington certificate**, for `n ≤ 2^128`. -/
theorem lucas_cert128 {n a : Nat} (qs : List Nat) (hn : 2 ≤ n) (hn128 : n ≤ 2 ^ 128)
    (hqs : ∀ q ∈ qs, IsPrime q) (hprod : qs.foldr (· * ·) 1 = n - 1)
    (hpow : powMod128 a (n - 1) n = 1)
    (hcop : ∀ q ∈ qs, Nat.gcd (powMod128 a ((n - 1) / q) n + n - 1) n = 1) : IsPrime n := by
  haveI : NeZero n := ⟨by omega⟩
  -- every prime factor r of n equals n
  have key : ∀ r, IsPrime r → r ∣ n → r = n := by
    intro r hr hrn
    haveI : NeZero r := ⟨by have := hr.1; omega⟩
    let A : Fin r := Fin.ofNat r a
    have hA : A ^ (n - 1) = 1 := by
      have h1 := powMod128_spec (m := n) a (n - 1) (by omega)
      rw [hpow] at h1
      have h2 := ofNat_eq_of_dvd hrn h1
      rw [ofNat_pow, ofNat_one] at h2
      exact h2.symm
    have hA0 : A ≠ 0 := by
      intro h0
      rw [h0] at hA
      have e : n - 1 = (n - 2) + 1 := by omega
      rw [e, pow_succ'] at hA
      exact one_ne_zero_of_two_le hr.1 (by grind)
    have hF : A ^ (r - 1) = 1 := fermat hr hA0
    have hnot : ∀ q ∈ qs, A ^ ((n - 1) / q) ≠ 1 := by
      intro q hq hAq
      have h1 := powMod128_spec (m := n) a ((n - 1) / q) (by have := Nat.div_le_self (n - 1) q; omega)
      have h2 := ofNat_eq_of_dvd hrn h1
      rw [ofNat_pow] at h2
      change Fin.ofNat r _ = A ^ _ at h2
      rw [hAq] at h2
      -- so v := powMod128 .. ≡ 1 (mod r), hence r ∣ v + n - 1
      have hv : (powMod128 a ((n - 1) / q) n) % r = 1 := by
        have := congrArg Fin.val h2
        simp only [Fin.val_ofNat] at this
        rw [this]; show 1 % r = 1; exact Nat.mod_eq_of_lt (by have := hr.1; omega)
      have hdvd : r ∣ powMod128 a ((n - 1) / q) n + n - 1 := by
        obtain ⟨k, hk⟩ := hrn
        have e := Nat.div_add_mod (powMod128 a ((n - 1) / q) n) r
        rw [hv] at e
        refine ⟨(powMod128 a ((n - 1) / q) n) / r + k, ?_⟩
        rw [Nat.mul_add, ← hk]
        omega
      have := Nat.dvd_gcd hdvd hrn
      rw [hcop q hq] at this
      have := Nat.le_of_dvd (by decide) this
      have := hr.1
      omega
    -- g = gcd(n-1, r-1) satisfies A^g = 1; it must be all of n-1
    let g := Nat.gcd (n - 1) (r - 1)
    have hAg : A ^ g = 1 := pow_gcd_eq_one _ _ hA hF
    have hg_dvd : g ∣ n - 1 := Nat.gcd_dvd_left _ _
    have hg_eq : g = n - 1 := by
      apply Classical.byContradiction
      intro hne
      obtain ⟨k, hk⟩ := hg_dvd
      have hgpos : 0 < g := Nat.gcd_pos_of_pos_left _ (by omega)
      have hk2 : 2 ≤ k := by
        rcases k with _ | _ | k
        · omega
        · omega
        · omega
      obtain ⟨q, hq, hqk⟩ := exists_prime_dvd k hk2
      have hqn : q ∣ n - 1 := by
        rw [hk]; exact Nat.dvd_trans hqk (Nat.dvd_mul_left k g)
      have hqmem : q ∈ qs := prime_mem_of_dvd_prod hq qs hqs (hprod ▸ hqn)
      have hdiv : (n - 1) / q = g * (k / q) := by
        rw [hk]
        obtain ⟨j, hj⟩ := hqk
        rw [hj, Nat.mul_comm q j, ← Nat.mul_assoc,
          Nat.mul_div_cancel _ (by have := hq.1; omega),
          Nat.mul_div_cancel _ (by have := hq.1; omega)]
      apply hnot q hqmem
      rw [hdiv, pow_mul', hAg, one_pow']
    have hdvd : n - 1 ∣ r - 1 := hg_eq ▸ Nat.gcd_dvd_right _ _
    have hle : n - 1 ≤ r - 1 := Nat.le_of_dvd (by have := hr.1; omega) hdvd
    have hrle : r ≤ n := Nat.le_of_dvd (by omega) hrn
    omega
  refine ⟨hn, fun d hd => ?_⟩
  by_cases hd1 : d = 1
  · exact Or.inl hd1
  · right
    have hd0 : d ≠ 0 := by rintro rfl; simp at hd; omega
    obtain ⟨r, hr, hrd⟩ := exists_prime_dvd d (by omega)
    have hrn := key r hr (Nat.dvd_trans hrd hd)
    rw [hrn] at hrd
    exact Nat.dvd_antisymm hd hrd


theorem prime_174763 : IsPrime 174763 := by
  apply lucas_cert (a := 17) [2, 3, 3, 7, 19, 73] (by decide) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact isPrime_of_check (by decide +kernel)
    · exact isPrime_of_check (by decide +kernel)
    · exact isPrime_of_check (by decide +kernel)
    · exact isPrime_of_check (by decide +kernel)
    · exact isPrime_of_check (by decide +kernel)
    · exact isPrime_of_check (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro q hq
    have hall : ([2, 3, 3, 7, 19, 73] : List Nat).all (fun q => Nat.gcd (powMod 17 ((174763 - 1) / q) 174763 + 174763 - 1) 174763 == 1) = true := by decide +kernel
    exact beq_iff_eq.1 (List.all_eq_true.1 hall q hq)

theorem prime_699053 : IsPrime 699053 := by
  apply lucas_cert (a := 2) [2, 2, 174763] (by decide) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact isPrime_of_check (by decide +kernel)
    · exact isPrime_of_check (by decide +kernel)
    · exact prime_174763
  · decide +kernel
  · decide +kernel
  · intro q hq
    have hall : ([2, 2, 174763] : List Nat).all (fun q => Nat.gcd (powMod 2 ((699053 - 1) / q) 699053 + 699053 - 1) 699053 == 1) = true := by decide +kernel
    exact beq_iff_eq.1 (List.all_eq_true.1 hall q hq)

theorem prime_77158673929 : IsPrime 77158673929 := by
  apply lucas_cert (a := 11) [2, 2, 2, 3, 3, 3, 7, 73, 699053] (by decide) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact isPrime_of_check (by decide +kernel)
    · exact isPrime_of_check (by decide +kernel)
    · exact isPrime_of_check (by decide +kernel)
    · exact isPrime_of_check (by decide +kernel)
    · exact isPrime_of_check (by decide +kernel)
    · exact isPrime_of_check (by decide +kernel)
    · exact isPrime_of_check (by decide +kernel)
    · exact isPrime_of_check (by decide +kernel)
    · exact prime_699053
  · decide +kernel
  · decide +kernel
  · intro q hq
    have hall : ([2, 2, 2, 3, 3, 3, 7, 73, 699053] : List Nat).all (fun q => Nat.gcd (powMod 11 ((77158673929 - 1) / q) 77158673929 + 77158673929 - 1) 77158673929 == 1) = true := by decide +kernel
    exact beq_iff_eq.1 (List.all_eq_true.1 hall q hq)

theorem prime_649657 : IsPrime 649657 := by
  apply lucas_cert (a := 5) [2, 2, 2, 3, 3, 7, 1289] (by decide) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact isPrime_of_check (by decide +kernel)
    · exact isPrime_of_check (by decide +kernel)
    · exact isPrime_of_check (by decide +kernel)
    · exact isPrime_of_check (by decide +kernel)
    · exact isPrime_of_check (by decide +kernel)
    · exact isPrime_of_check (by decide +kernel)
    · exact isPrime_of_check (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro q hq
    have hall : ([2, 2, 2, 3, 3, 7, 1289] : List Nat).all (fun q => Nat.gcd (powMod 5 ((649657 - 1) / q) 649657 + 649657 - 1) 649657 == 1) = true := by decide +kernel
    exact beq_iff_eq.1 (List.all_eq_true.1 hall q hq)

theorem prime_92737 : IsPrime 92737 := by
  apply lucas_cert (a := 5) [2, 2, 2, 2, 2, 2, 3, 3, 7, 23] (by decide) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact isPrime_of_check (by decide +kernel)
    · exact isPrime_of_check (by decide +kernel)
    · exact isPrime_of_check (by decide +kernel)
    · exact isPrime_of_check (by decide +kernel)
    · exact isPrime_of_check (by decide +kernel)
    · exact isPrime_of_check (by decide +kernel)
    · exact isPrime_of_check (by decide +kernel)
    · exact isPrime_of_check (by decide +kernel)
    · exact isPrime_of_check (by decide +kernel)
    · exact isPrime_of_check (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro q hq
    have hall : ([2, 2, 2, 2, 2, 2, 3, 3, 7, 23] : List Nat).all (fun q => Nat.gcd (powMod 5 ((92737 - 1) / q) 92737 + 92737 - 1) 92737 == 1) = true := by decide +kernel
    exact beq_iff_eq.1 (List.all_eq_true.1 hall q hq)

theorem prime_5419 : IsPrime 5419 := by
  apply lucas_cert (a := 3) [2, 3, 3, 7, 43] (by decide) (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact isPrime_of_check (by decide +kernel)
    · exact isPrime_of_check (by decide +kernel)
    · exact isPrime_of_check (by decide +kernel)
    · exact isPrime_of_check (by decide +kernel)
    · exact isPrime_of_check (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro q hq
    have hall : ([2, 3, 3, 7, 43] : List Nat).all (fun q => Nat.gcd (powMod 3 ((5419 - 1) / q) 5419 + 5419 - 1) 5419 == 1) = true := by decide +kernel
    exact beq_iff_eq.1 (List.all_eq_true.1 hall q hq)

/-! ## The modulus `2^127 - 1` -/

/-- `2^127 - 1`. -/
abbrev P127 : Nat := 170141183460469231731687303715884105727

theorem P127_eq : P127 = 2 ^ 127 - 1 := by decide +kernel

instance : NeZero P127 := ⟨by decide +kernel⟩

/-- The factor list of `P127 - 1`. -/
def qs127 : List Nat := [2, 3, 3, 3, 7, 7, 19, 43, 73, 127, 337, 5419, 92737, 649657, 77158673929]

theorem P127_prime : IsPrime P127 := by
  apply lucas_cert128 (a := 43) qs127 (by decide +kernel) (by decide +kernel)
  · intro q hq
    simp only [qs127, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact isPrime_of_check (by decide +kernel)
    · exact isPrime_of_check (by decide +kernel)
    · exact isPrime_of_check (by decide +kernel)
    · exact isPrime_of_check (by decide +kernel)
    · exact isPrime_of_check (by decide +kernel)
    · exact isPrime_of_check (by decide +kernel)
    · exact isPrime_of_check (by decide +kernel)
    · exact isPrime_of_check (by decide +kernel)
    · exact isPrime_of_check (by decide +kernel)
    · exact isPrime_of_check (by decide +kernel)
    · exact isPrime_of_check (by decide +kernel)
    · exact prime_5419
    · exact prime_92737
    · exact prime_649657
    · exact prime_77158673929
  · decide +kernel
  · decide +kernel
  · intro q hq
    have hall : qs127.all (fun q => Nat.gcd (powMod128 43 ((P127 - 1) / q) P127 + P127 - 1) P127 == 1)
        = true := by decide +kernel
    exact beq_iff_eq.1 (List.all_eq_true.1 hall q hq)

theorem P127_mod4 : P127 % 4 = 3 := by decide +kernel

/-- `2^127 - 1` satisfies Theorem B's hypotheses. -/
theorem P127_good : Good P127 := good_of_prime P127_prime P127_mod4

/-- **Theorem B for `2^127 - 1`**: the fold's maximum differential probability is
exactly `1/p`, reached only at mirror pairs; every other pair has at most 6 solutions. -/
theorem m127_fold_differential {a b a' b' : Fin P127} (hab : ¬(a = 0 ∧ b = 0))
    (L : List (Fin P127 × Fin P127)) (hL : L.Nodup) (hsol : ∀ z ∈ L, Sol a b a' b' z) :
    L.length ≤ P127 ∧ (L.length = P127 → Mirror a b a' b') ∧
      (¬Mirror a b a' b' → L.length ≤ 6) :=
  max_differential P127_good (by decide +kernel) hab L hL hsol

/-- **Theorem H for `2^127 - 1`**: every output of the fold has at most 6 preimages. -/
theorem m127_fold_preimages (o : Fin P127 × Fin P127) :
    RightPairs.AtMost (fun z : Fin P127 × Fin P127 => bsFold z.1 z.2 = o) 6 :=
  Preimage.preimages_le_six P127_good o

/-- **The fold's first-word approximations over `2^127 - 1`**: one value `2p - 1` times,
every other value `p - 1` times. -/
theorem m127_first_word {w : Fin P127} (hw : w ≠ 0) (u₁ u₂ : Fin P127) :
    (RightPairs.AtMost (fun z => LinearFold.approx w u₁ u₂ z = LinearFold.c0 w u₁ u₂)
        (2 * P127 - 1) ∧
      ∃ L : List (Fin P127 × Fin P127), L.Nodup ∧ L.length = 2 * P127 - 1 ∧
        ∀ z ∈ L, LinearFold.approx w u₁ u₂ z = LinearFold.c0 w u₁ u₂) ∧
    ∀ t, t ≠ LinearFold.c0 w u₁ u₂ →
      (RightPairs.AtMost (fun z => LinearFold.approx w u₁ u₂ z = t) (P127 - 1) ∧
        ∃ L : List (Fin P127 × Fin P127), L.Nodup ∧ L.length = P127 - 1 ∧
          ∀ z ∈ L, LinearFold.approx w u₁ u₂ z = t) :=
  LinearFold.first_word_exact P127_prime (by decide +kernel) hw u₁ u₂

end MonsterHash
