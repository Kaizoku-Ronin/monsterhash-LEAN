/-
`2^521 − 1` is prime, checked by the Lean kernel: the modulus of the high-security tier.

Lucas–Pocklington certificate, as in `M127.lean`, with exponents up to `2^528`:
    n − 1 = 2 · (2^520 − 1)
          = 2 · 3 · 5² · 11 · 17 · 31 · 41 · 53 · 131 · 157 · 521 · 1613 · 2731 · 8191 · 42641
            · 51481 · 61681 · 409891 · 858001 · 5746001 · 7623851 · 34110701 · 308761441
            · 2400573761 · 65427463921 · 108140989558681 · 145295143558111
            · 173308343918874810521923841
and witness `a = 3`.  The factors above 2000 carry their own certificates (29 in all, the
largest an 88-bit prime), down to factors small enough for trial division.  Everything is
evaluated by `decide +kernel` (kernel reduction, GMP-backed `Nat`), not `native_decide`.
-/
import MonsterHash.M127

namespace MonsterHash
open Fold

/-- Modular exponentiation for exponents below `2^528`. -/
def powMod528 (b e m : Nat) : Nat := powModAux 528 (b % m) e m (1 % m)

theorem powMod528_spec {m : Nat} [NeZero m] (b e : Nat) (he : e < 2 ^ 528) :
    Fin.ofNat m (powMod528 b e m) = Fin.ofNat m (b ^ e) := by
  unfold powMod528
  rw [powModAux_spec 528 _ _ _ he, ofNat_mod, ofNat_mod, ofNat_one, ofNat_pow]
  grind

/-- **Lucas–Pocklington certificate**, for `n ≤ 2^528`. -/
theorem lucas_cert528 {n a : Nat} (qs : List Nat) (hn : 2 ≤ n) (hn528 : n ≤ 2 ^ 528)
    (hqs : ∀ q ∈ qs, IsPrime q) (hprod : qs.foldr (· * ·) 1 = n - 1)
    (hpow : powMod528 a (n - 1) n = 1)
    (hcop : ∀ q ∈ qs, Nat.gcd (powMod528 a ((n - 1) / q) n + n - 1) n = 1) : IsPrime n := by
  haveI : NeZero n := ⟨by omega⟩
  -- every prime factor r of n equals n
  have key : ∀ r, IsPrime r → r ∣ n → r = n := by
    intro r hr hrn
    haveI : NeZero r := ⟨by have := hr.1; omega⟩
    let A : Fin r := Fin.ofNat r a
    have hA : A ^ (n - 1) = 1 := by
      have h1 := powMod528_spec (m := n) a (n - 1) (by omega)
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
      have h1 := powMod528_spec (m := n) a ((n - 1) / q) (by have := Nat.div_le_self (n - 1) q; omega)
      have h2 := ofNat_eq_of_dvd hrn h1
      rw [ofNat_pow] at h2
      change Fin.ofNat r _ = A ^ _ at h2
      rw [hAq] at h2
      -- so v := powMod528 .. ≡ 1 (mod r), hence r ∣ v + n - 1
      have hv : (powMod528 a ((n - 1) / q) n) % r = 1 := by
        have := congrArg Fin.val h2
        simp only [Fin.val_ofNat] at this
        rw [this]; show 1 % r = 1; exact Nat.mod_eq_of_lt (by have := hr.1; omega)
      have hdvd : r ∣ powMod528 a ((n - 1) / q) n + n - 1 := by
        obtain ⟨k, hk⟩ := hrn
        have e := Nat.div_add_mod (powMod528 a ((n - 1) / q) n) r
        rw [hv] at e
        refine ⟨(powMod528 a ((n - 1) / q) n) / r + k, ?_⟩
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


/-! ## The modulus `2^521 − 1` -/

/-- `2^521 − 1`, the field prime of NIST P-521. -/
abbrev P521 : Nat := 6864797660130609714981900799081393217269435300143305409394463459185543183397656052122559640661454554977296311391480858037121987999716643812574028291115057151

theorem P521_eq : P521 = 2 ^ 521 - 1 := by decide +kernel

instance : NeZero P521 := ⟨by decide +kernel⟩

theorem prime_2437 : IsPrime 2437 := by
  apply lucas_cert (a := 2) [2, 2, 3, 7, 29] (by decide +kernel) (by decide +kernel)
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
    have hall : ([2, 2, 3, 7, 29] : List Nat).all (fun q => Nat.gcd (powMod 2 ((2437 - 1) / q) 2437 + 2437 - 1) 2437 == 1) = true := by decide +kernel
    exact beq_iff_eq.1 (List.all_eq_true.1 hall q hq)

theorem prime_2731 : IsPrime 2731 := by
  apply lucas_cert (a := 3) [2, 3, 5, 7, 13] (by decide +kernel) (by decide +kernel)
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
    have hall : ([2, 3, 5, 7, 13] : List Nat).all (fun q => Nat.gcd (powMod 3 ((2731 - 1) / q) 2731 + 2731 - 1) 2731 == 1) = true := by decide +kernel
    exact beq_iff_eq.1 (List.all_eq_true.1 hall q hq)

theorem prime_3191 : IsPrime 3191 := by
  apply lucas_cert (a := 11) [2, 5, 11, 29] (by decide +kernel) (by decide +kernel)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact isPrime_of_check (by decide +kernel)
    · exact isPrime_of_check (by decide +kernel)
    · exact isPrime_of_check (by decide +kernel)
    · exact isPrime_of_check (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro q hq
    have hall : ([2, 5, 11, 29] : List Nat).all (fun q => Nat.gcd (powMod 11 ((3191 - 1) / q) 3191 + 3191 - 1) 3191 == 1) = true := by decide +kernel
    exact beq_iff_eq.1 (List.all_eq_true.1 hall q hq)

theorem prime_8191 : IsPrime 8191 := by
  apply lucas_cert (a := 17) [2, 3, 3, 5, 7, 13] (by decide +kernel) (by decide +kernel)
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
    have hall : ([2, 3, 3, 5, 7, 13] : List Nat).all (fun q => Nat.gcd (powMod 17 ((8191 - 1) / q) 8191 + 8191 - 1) 8191 == 1) = true := by decide +kernel
    exact beq_iff_eq.1 (List.all_eq_true.1 hall q hq)

theorem prime_23609 : IsPrime 23609 := by
  apply lucas_cert (a := 6) [2, 2, 2, 13, 227] (by decide +kernel) (by decide +kernel)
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
    have hall : ([2, 2, 2, 13, 227] : List Nat).all (fun q => Nat.gcd (powMod 6 ((23609 - 1) / q) 23609 + 23609 - 1) 23609 == 1) = true := by decide +kernel
    exact beq_iff_eq.1 (List.all_eq_true.1 hall q hq)

theorem prime_28793 : IsPrime 28793 := by
  apply lucas_cert (a := 3) [2, 2, 2, 59, 61] (by decide +kernel) (by decide +kernel)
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
    have hall : ([2, 2, 2, 59, 61] : List Nat).all (fun q => Nat.gcd (powMod 3 ((28793 - 1) / q) 28793 + 28793 - 1) 28793 == 1) = true := by decide +kernel
    exact beq_iff_eq.1 (List.all_eq_true.1 hall q hq)

theorem prime_42641 : IsPrime 42641 := by
  apply lucas_cert (a := 3) [2, 2, 2, 2, 5, 13, 41] (by decide +kernel) (by decide +kernel)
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
    have hall : ([2, 2, 2, 2, 5, 13, 41] : List Nat).all (fun q => Nat.gcd (powMod 3 ((42641 - 1) / q) 42641 + 42641 - 1) 42641 == 1) = true := by decide +kernel
    exact beq_iff_eq.1 (List.all_eq_true.1 hall q hq)

theorem prime_49481 : IsPrime 49481 := by
  apply lucas_cert (a := 3) [2, 2, 2, 5, 1237] (by decide +kernel) (by decide +kernel)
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
    have hall : ([2, 2, 2, 5, 1237] : List Nat).all (fun q => Nat.gcd (powMod 3 ((49481 - 1) / q) 49481 + 49481 - 1) 49481 == 1) = true := by decide +kernel
    exact beq_iff_eq.1 (List.all_eq_true.1 hall q hq)

theorem prime_51481 : IsPrime 51481 := by
  apply lucas_cert (a := 17) [2, 2, 2, 3, 3, 5, 11, 13] (by decide +kernel) (by decide +kernel)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    have hall : ([2, 2, 2, 3, 3, 5, 11, 13] : List Nat).all (fun q => Nat.gcd (powMod 17 ((51481 - 1) / q) 51481 + 51481 - 1) 51481 == 1) = true := by decide +kernel
    exact beq_iff_eq.1 (List.all_eq_true.1 hall q hq)

theorem prime_61681 : IsPrime 61681 := by
  apply lucas_cert (a := 29) [2, 2, 2, 2, 3, 5, 257] (by decide +kernel) (by decide +kernel)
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
    have hall : ([2, 2, 2, 2, 3, 5, 257] : List Nat).all (fun q => Nat.gcd (powMod 29 ((61681 - 1) / q) 61681 + 61681 - 1) 61681 == 1) = true := by decide +kernel
    exact beq_iff_eq.1 (List.all_eq_true.1 hall q hq)

theorem prime_409891 : IsPrime 409891 := by
  apply lucas_cert (a := 14) [2, 3, 5, 13, 1051] (by decide +kernel) (by decide +kernel)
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
    have hall : ([2, 3, 5, 13, 1051] : List Nat).all (fun q => Nat.gcd (powMod 14 ((409891 - 1) / q) 409891 + 409891 - 1) 409891 == 1) = true := by decide +kernel
    exact beq_iff_eq.1 (List.all_eq_true.1 hall q hq)

theorem prime_858001 : IsPrime 858001 := by
  apply lucas_cert (a := 17) [2, 2, 2, 2, 3, 5, 5, 5, 11, 13] (by decide +kernel) (by decide +kernel)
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
    have hall : ([2, 2, 2, 2, 3, 5, 5, 5, 11, 13] : List Nat).all (fun q => Nat.gcd (powMod 17 ((858001 - 1) / q) 858001 + 858001 - 1) 858001 == 1) = true := by decide +kernel
    exact beq_iff_eq.1 (List.all_eq_true.1 hall q hq)

theorem prime_2995763 : IsPrime 2995763 := by
  apply lucas_cert (a := 2) [2, 7, 7, 7, 11, 397] (by decide +kernel) (by decide +kernel)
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
    have hall : ([2, 7, 7, 7, 11, 397] : List Nat).all (fun q => Nat.gcd (powMod 2 ((2995763 - 1) / q) 2995763 + 2995763 - 1) 2995763 == 1) = true := by decide +kernel
    exact beq_iff_eq.1 (List.all_eq_true.1 hall q hq)

theorem prime_5746001 : IsPrime 5746001 := by
  apply lucas_cert (a := 15) [2, 2, 2, 2, 5, 5, 5, 13, 13, 17] (by decide +kernel) (by decide +kernel)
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
    have hall : ([2, 2, 2, 2, 5, 5, 5, 13, 13, 17] : List Nat).all (fun q => Nat.gcd (powMod 15 ((5746001 - 1) / q) 5746001 + 5746001 - 1) 5746001 == 1) = true := by decide +kernel
    exact beq_iff_eq.1 (List.all_eq_true.1 hall q hq)

theorem prime_7623851 : IsPrime 7623851 := by
  apply lucas_cert (a := 6) [2, 5, 5, 13, 37, 317] (by decide +kernel) (by decide +kernel)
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
    have hall : ([2, 5, 5, 13, 37, 317] : List Nat).all (fun q => Nat.gcd (powMod 6 ((7623851 - 1) / q) 7623851 + 7623851 - 1) 7623851 == 1) = true := by decide +kernel
    exact beq_iff_eq.1 (List.all_eq_true.1 hall q hq)

theorem prime_8620289 : IsPrime 8620289 := by
  apply lucas_cert (a := 3) [2, 2, 2, 2, 2, 2, 2, 2, 151, 223] (by decide +kernel) (by decide +kernel)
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
    have hall : ([2, 2, 2, 2, 2, 2, 2, 2, 151, 223] : List Nat).all (fun q => Nat.gcd (powMod 3 ((8620289 - 1) / q) 8620289 + 8620289 - 1) 8620289 == 1) = true := by decide +kernel
    exact beq_iff_eq.1 (List.all_eq_true.1 hall q hq)

theorem prime_9211861 : IsPrime 9211861 := by
  apply lucas_cert (a := 2) [2, 2, 3, 3, 3, 5, 7, 2437] (by decide +kernel) (by decide +kernel)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact isPrime_of_check (by decide +kernel)
    · exact isPrime_of_check (by decide +kernel)
    · exact isPrime_of_check (by decide +kernel)
    · exact isPrime_of_check (by decide +kernel)
    · exact isPrime_of_check (by decide +kernel)
    · exact isPrime_of_check (by decide +kernel)
    · exact isPrime_of_check (by decide +kernel)
    · exact prime_2437
  · decide +kernel
  · decide +kernel
  · intro q hq
    have hall : ([2, 2, 3, 3, 3, 5, 7, 2437] : List Nat).all (fun q => Nat.gcd (powMod 2 ((9211861 - 1) / q) 9211861 + 9211861 - 1) 9211861 == 1) = true := by decide +kernel
    exact beq_iff_eq.1 (List.all_eq_true.1 hall q hq)

theorem prime_34110701 : IsPrime 34110701 := by
  apply lucas_cert (a := 15) [2, 2, 5, 5, 13, 19, 1381] (by decide +kernel) (by decide +kernel)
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
    have hall : ([2, 2, 5, 5, 13, 19, 1381] : List Nat).all (fun q => Nat.gcd (powMod 15 ((34110701 - 1) / q) 34110701 + 34110701 - 1) 34110701 == 1) = true := by decide +kernel
    exact beq_iff_eq.1 (List.all_eq_true.1 hall q hq)

theorem prime_308761441 : IsPrime 308761441 := by
  apply lucas_cert (a := 17) [2, 2, 2, 2, 2, 3, 5, 13, 49481] (by decide +kernel) (by decide +kernel)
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
    · exact prime_49481
  · decide +kernel
  · decide +kernel
  · intro q hq
    have hall : ([2, 2, 2, 2, 2, 3, 5, 13, 49481] : List Nat).all (fun q => Nat.gcd (powMod 17 ((308761441 - 1) / q) 308761441 + 308761441 - 1) 308761441 == 1) = true := by decide +kernel
    exact beq_iff_eq.1 (List.all_eq_true.1 hall q hq)

theorem prime_2400573761 : IsPrime 2400573761 := by
  apply lucas_cert (a := 3) [2, 2, 2, 2, 2, 2, 5, 13, 347, 1663] (by decide +kernel) (by decide +kernel)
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
    have hall : ([2, 2, 2, 2, 2, 2, 5, 13, 347, 1663] : List Nat).all (fun q => Nat.gcd (powMod 3 ((2400573761 - 1) / q) 2400573761 + 2400573761 - 1) 2400573761 == 1) = true := by decide +kernel
    exact beq_iff_eq.1 (List.all_eq_true.1 hall q hq)

theorem prime_2534364967 : IsPrime 2534364967 := by
  apply lucas_cert (a := 3) [2, 3, 7, 7, 8620289] (by decide +kernel) (by decide +kernel)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact isPrime_of_check (by decide +kernel)
    · exact isPrime_of_check (by decide +kernel)
    · exact isPrime_of_check (by decide +kernel)
    · exact isPrime_of_check (by decide +kernel)
    · exact prime_8620289
  · decide +kernel
  · decide +kernel
  · intro q hq
    have hall : ([2, 3, 7, 7, 8620289] : List Nat).all (fun q => Nat.gcd (powMod 3 ((2534364967 - 1) / q) 2534364967 + 2534364967 - 1) 2534364967 == 1) = true := by decide +kernel
    exact beq_iff_eq.1 (List.all_eq_true.1 hall q hq)

theorem prime_24098228377 : IsPrime 24098228377 := by
  apply lucas_cert (a := 7) [2, 2, 2, 3, 109, 9211861] (by decide +kernel) (by decide +kernel)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact isPrime_of_check (by decide +kernel)
    · exact isPrime_of_check (by decide +kernel)
    · exact isPrime_of_check (by decide +kernel)
    · exact isPrime_of_check (by decide +kernel)
    · exact isPrime_of_check (by decide +kernel)
    · exact prime_9211861
  · decide +kernel
  · decide +kernel
  · intro q hq
    have hall : ([2, 2, 2, 3, 109, 9211861] : List Nat).all (fun q => Nat.gcd (powMod 7 ((24098228377 - 1) / q) 24098228377 + 24098228377 - 1) 24098228377 == 1) = true := by decide +kernel
    exact beq_iff_eq.1 (List.all_eq_true.1 hall q hq)

theorem prime_65427463921 : IsPrime 65427463921 := by
  apply lucas_cert (a := 17) [2, 2, 2, 2, 3, 5, 7, 13, 2995763] (by decide +kernel) (by decide +kernel)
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
    · exact prime_2995763
  · decide +kernel
  · decide +kernel
  · intro q hq
    have hall : ([2, 2, 2, 2, 3, 5, 7, 13, 2995763] : List Nat).all (fun q => Nat.gcd (powMod 17 ((65427463921 - 1) / q) 65427463921 + 65427463921 - 1) 65427463921 == 1) = true := by decide +kernel
    exact beq_iff_eq.1 (List.all_eq_true.1 hall q hq)

theorem prime_674750394557 : IsPrime 674750394557 := by
  apply lucas_cert (a := 2) [2, 2, 7, 24098228377] (by decide +kernel) (by decide +kernel)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact isPrime_of_check (by decide +kernel)
    · exact isPrime_of_check (by decide +kernel)
    · exact isPrime_of_check (by decide +kernel)
    · exact prime_24098228377
  · decide +kernel
  · decide +kernel
  · intro q hq
    have hall : ([2, 2, 7, 24098228377] : List Nat).all (fun q => Nat.gcd (powMod 2 ((674750394557 - 1) / q) 674750394557 + 674750394557 - 1) 674750394557 == 1) = true := by decide +kernel
    exact beq_iff_eq.1 (List.all_eq_true.1 hall q hq)

theorem prime_108140989558681 : IsPrime 108140989558681 := by
  apply lucas_cert (a := 17) [2, 2, 2, 3, 3, 5, 13, 683, 1433, 23609] (by decide +kernel) (by decide +kernel)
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
    · exact prime_23609
  · decide +kernel
  · decide +kernel
  · intro q hq
    have hall : ([2, 2, 2, 3, 3, 5, 13, 683, 1433, 23609] : List Nat).all (fun q => Nat.gcd (powMod 17 ((108140989558681 - 1) / q) 108140989558681 + 108140989558681 - 1) 108140989558681 == 1) = true := by decide +kernel
    exact beq_iff_eq.1 (List.all_eq_true.1 hall q hq)

theorem prime_145295143558111 : IsPrime 145295143558111 := by
  apply lucas_cert (a := 7) [2, 3, 3, 5, 7, 7, 13, 2534364967] (by decide +kernel) (by decide +kernel)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact isPrime_of_check (by decide +kernel)
    · exact isPrime_of_check (by decide +kernel)
    · exact isPrime_of_check (by decide +kernel)
    · exact isPrime_of_check (by decide +kernel)
    · exact isPrime_of_check (by decide +kernel)
    · exact isPrime_of_check (by decide +kernel)
    · exact isPrime_of_check (by decide +kernel)
    · exact prime_2534364967
  · decide +kernel
  · decide +kernel
  · intro q hq
    have hall : ([2, 3, 3, 5, 7, 7, 13, 2534364967] : List Nat).all (fun q => Nat.gcd (powMod 7 ((145295143558111 - 1) / q) 145295143558111 + 145295143558111 - 1) 145295143558111 == 1) = true := by decide +kernel
    exact beq_iff_eq.1 (List.all_eq_true.1 hall q hq)

theorem prime_361725589517273017 : IsPrime 361725589517273017 := by
  apply lucas_cert (a := 17) [2, 2, 2, 3, 7, 3191, 674750394557] (by decide +kernel) (by decide +kernel)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact isPrime_of_check (by decide +kernel)
    · exact isPrime_of_check (by decide +kernel)
    · exact isPrime_of_check (by decide +kernel)
    · exact isPrime_of_check (by decide +kernel)
    · exact isPrime_of_check (by decide +kernel)
    · exact prime_3191
    · exact prime_674750394557
  · decide +kernel
  · decide +kernel
  · intro q hq
    have hall : ([2, 2, 2, 3, 7, 3191, 674750394557] : List Nat).all (fun q => Nat.gcd (powMod 17 ((361725589517273017 - 1) / q) 361725589517273017 + 361725589517273017 - 1) 361725589517273017 == 1) = true := by decide +kernel
    exact beq_iff_eq.1 (List.all_eq_true.1 hall q hq)

theorem prime_173308343918874810521923841 : IsPrime 173308343918874810521923841 := by
  apply lucas_cert128 (a := 3) [2, 2, 2, 2, 2, 2, 2, 2, 5, 13, 28793, 361725589517273017] (by decide +kernel) (by decide +kernel)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    · exact prime_28793
    · exact prime_361725589517273017
  · decide +kernel
  · decide +kernel
  · intro q hq
    have hall : ([2, 2, 2, 2, 2, 2, 2, 2, 5, 13, 28793, 361725589517273017] : List Nat).all (fun q => Nat.gcd (powMod128 3 ((173308343918874810521923841 - 1) / q) 173308343918874810521923841 + 173308343918874810521923841 - 1) 173308343918874810521923841 == 1) = true := by decide +kernel
    exact beq_iff_eq.1 (List.all_eq_true.1 hall q hq)

/-- The factor list of `P521 - 1` = 2 · (2^520 − 1). -/
def qs521 : List Nat := [2, 3, 5, 5, 11, 17, 31, 41, 53, 131, 157, 521, 1613, 2731, 8191, 42641, 51481, 61681, 409891, 858001, 5746001, 7623851, 34110701, 308761441, 2400573761, 65427463921, 108140989558681, 145295143558111, 173308343918874810521923841]

theorem P521_prime : IsPrime P521 := by
  apply lucas_cert528 (a := 3) qs521 (by decide +kernel) (by decide +kernel)
  · intro q hq
    simp only [qs521, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    · exact isPrime_of_check (by decide +kernel)
    · exact isPrime_of_check (by decide +kernel)
    · exact prime_2731
    · exact prime_8191
    · exact prime_42641
    · exact prime_51481
    · exact prime_61681
    · exact prime_409891
    · exact prime_858001
    · exact prime_5746001
    · exact prime_7623851
    · exact prime_34110701
    · exact prime_308761441
    · exact prime_2400573761
    · exact prime_65427463921
    · exact prime_108140989558681
    · exact prime_145295143558111
    · exact prime_173308343918874810521923841
  · decide +kernel
  · decide +kernel
  · intro q hq
    have hall : (qs521 : List Nat).all (fun q => Nat.gcd (powMod528 3 ((P521 - 1) / q) P521 + P521 - 1) P521 == 1) = true := by decide +kernel
    exact beq_iff_eq.1 (List.all_eq_true.1 hall q hq)

theorem P521_mod4 : P521 % 4 = 3 := by decide +kernel

/-- `2^521 − 1` satisfies Theorem B's hypotheses. -/
theorem P521_good : Good P521 := good_of_prime P521_prime P521_mod4

end MonsterHash
