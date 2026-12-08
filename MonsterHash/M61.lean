/-
`2^61 - 1` is prime, checked by the Lean kernel.

Lucas–Pocklington certificate: with `n - 1 = 2·3²·5²·7·11·13·31·41·61·151·331·1321`
and witness `a = 37`,
    37^(n-1) ≡ 1 (mod n)   and   gcd(37^((n-1)/q) - 1, n) = 1  for each prime q | n-1.
Then every prime factor `r` of `n` has `n - 1 | r - 1`, so `r = n`.

The certificate is evaluated by `decide` (kernel reduction, GMP-backed `Nat`),
not `native_decide`, so nothing beyond the kernel is trusted.
-/
import MonsterHash.Fermat

namespace MonsterHash
open Fold

/-! ## Modular exponentiation that the kernel can evaluate -/

/-- Square-and-multiply with an explicit fuel bound (structural recursion). -/
def powModAux : Nat → Nat → Nat → Nat → Nat → Nat
  | 0, _, _, _, acc => acc
  | fuel + 1, b, e, m, acc =>
    if e = 0 then acc
    else powModAux fuel (b * b % m) (e / 2) m (if e % 2 = 1 then acc * b % m else acc)

/-- `b ^ e % m` for `e < 2^64`. -/
def powMod (b e m : Nat) : Nat := powModAux 64 (b % m) e m (1 % m)

theorem ofNat_mod {m : Nat} [NeZero m] (x : Nat) : Fin.ofNat m (x % m) = Fin.ofNat m x := by
  apply Fin.ext; simp [Fin.val_ofNat]

theorem powModAux_spec {m : Nat} [NeZero m] :
    ∀ (fuel b e acc : Nat), e < 2 ^ fuel →
      Fin.ofNat m (powModAux fuel b e m acc) = Fin.ofNat m acc * (Fin.ofNat m b) ^ e
  | 0, b, e, acc, h => by
    have : e = 0 := by simp at h; omega
    subst this
    simp only [powModAux, pow_zero']
    grind
  | fuel + 1, b, e, acc, h => by
    simp only [powModAux]
    by_cases he : e = 0
    · subst he; simp only [↓reduceIte, pow_zero']; grind
    · simp only [he, ↓reduceIte]
      have h2 : e / 2 < 2 ^ fuel := by rw [Nat.pow_succ] at h; omega
      rw [powModAux_spec fuel _ _ _ h2, ofNat_mod, ofNat_mul]
      have hsq : Fin.ofNat m b * Fin.ofNat m b = (Fin.ofNat m b) ^ 2 := by grind
      rw [hsq, ← pow_mul']
      by_cases ho : e % 2 = 1
      · simp only [ho, ↓reduceIte]
        rw [ofNat_mod, ofNat_mul]
        have e2 : e = 2 * (e / 2) + 1 := by omega
        conv => rhs; rw [e2]
        rw [pow_succ']
        grind
      · simp only [ho, ↓reduceIte]
        have e2 : e = 2 * (e / 2) := by omega
        conv => rhs; rw [e2]

theorem powMod_spec {m : Nat} [NeZero m] (b e : Nat) (he : e < 2 ^ 64) :
    Fin.ofNat m (powMod b e m) = Fin.ofNat m (b ^ e) := by
  unfold powMod
  rw [powModAux_spec 64 _ _ _ he, ofNat_mod, ofNat_mod, ofNat_one, ofNat_pow]
  grind

/-! ## Small primes by trial division -/

def primeCheck (n : Nat) : Bool :=
  decide (2 ≤ n) && (List.range n).all (fun d => decide (d < 2) || n % d != 0)

theorem isPrime_of_check {n : Nat} (h : primeCheck n = true) : IsPrime n := by
  unfold primeCheck at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, bne_iff_ne, ne_eq] at h
  refine ⟨h.1, fun d hd => ?_⟩
  have hn : 0 < n := by omega
  have hdle : d ≤ n := Nat.le_of_dvd hn hd
  rcases Nat.lt_or_eq_of_le hdle with hlt | heq
  · rcases h.2 d hlt with h1 | h1
    · have : d ≠ 0 := by rintro rfl; simp at hd; omega
      left; omega
    · exact absurd (Nat.mod_eq_zero_of_dvd hd) h1
  · exact Or.inr heq

/-! ## Exponents -/

theorem pow_gcd_eq_one {r : Nat} [NeZero r] {A : Fin r} :
    ∀ x y : Nat, A ^ x = 1 → A ^ y = 1 → A ^ (Nat.gcd x y) = 1 := by
  intro x y
  induction x, y using Nat.gcd.induction with
  | H0 n => intro _ hn; rw [Nat.gcd_zero_left]; exact hn
  | H1 m n hm ih =>
    intro hAm hAn
    rw [Nat.gcd_rec]
    apply ih _ hAm
    have e : n = m * (n / m) + n % m := (Nat.div_add_mod n m).symm
    rw [e, pow_add', pow_mul', hAm, one_pow'] at hAn
    grind

/-! ## The certificate theorem -/

theorem ofNat_eq_of_dvd {n r : Nat} [NeZero n] [NeZero r] (hr : r ∣ n) {x y : Nat}
    (h : Fin.ofNat n x = Fin.ofNat n y) : Fin.ofNat r x = Fin.ofNat r y := by
  have := congrArg Fin.val h
  simp only [Fin.val_ofNat] at this
  apply Fin.ext
  simp only [Fin.val_ofNat]
  rw [← Nat.mod_mod_of_dvd x hr, ← Nat.mod_mod_of_dvd y hr, this]

/-- **Lucas–Pocklington certificate.** -/
theorem lucas_cert {n a : Nat} (qs : List Nat) (hn : 2 ≤ n) (hn64 : n ≤ 2 ^ 64)
    (hqs : ∀ q ∈ qs, IsPrime q) (hprod : qs.foldr (· * ·) 1 = n - 1)
    (hpow : powMod a (n - 1) n = 1)
    (hcop : ∀ q ∈ qs, Nat.gcd (powMod a ((n - 1) / q) n + n - 1) n = 1) : IsPrime n := by
  haveI : NeZero n := ⟨by omega⟩
  -- every prime factor r of n equals n
  have key : ∀ r, IsPrime r → r ∣ n → r = n := by
    intro r hr hrn
    haveI : NeZero r := ⟨by have := hr.1; omega⟩
    let A : Fin r := Fin.ofNat r a
    have hA : A ^ (n - 1) = 1 := by
      have h1 := powMod_spec (m := n) a (n - 1) (by omega)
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
      have h1 := powMod_spec (m := n) a ((n - 1) / q) (by have := Nat.div_le_self (n - 1) q; omega)
      have h2 := ofNat_eq_of_dvd hrn h1
      rw [ofNat_pow] at h2
      change Fin.ofNat r _ = A ^ _ at h2
      rw [hAq] at h2
      -- so v := powMod .. ≡ 1 (mod r), hence r ∣ v + n - 1
      have hv : (powMod a ((n - 1) / q) n) % r = 1 := by
        have := congrArg Fin.val h2
        simp only [Fin.val_ofNat] at this
        rw [this]; show 1 % r = 1; exact Nat.mod_eq_of_lt (by have := hr.1; omega)
      have hdvd : r ∣ powMod a ((n - 1) / q) n + n - 1 := by
        obtain ⟨k, hk⟩ := hrn
        have e := Nat.div_add_mod (powMod a ((n - 1) / q) n) r
        rw [hv] at e
        refine ⟨(powMod a ((n - 1) / q) n) / r + k, ?_⟩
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

/-! ## The MonsterHash modulus -/

/-- `p = 2^61 - 1`, the MonsterHash modulus. -/
abbrev P61 : Nat := 2305843009213693951

theorem P61_eq : P61 = 2 ^ 61 - 1 := by decide +kernel

instance : NeZero P61 := ⟨by decide +kernel⟩

/-- The factor list of `P61 - 1`. -/
def qs61 : List Nat := [2, 3, 3, 5, 5, 7, 11, 13, 31, 41, 61, 151, 331, 1321]

theorem P61_prime : IsPrime P61 := by
  apply lucas_cert (a := 37) qs61 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have hall : qs61.all primeCheck = true := by decide +kernel
    exact isPrime_of_check (List.all_eq_true.1 hall q hq)
  · decide +kernel
  · decide +kernel
  · intro q hq
    have hall : qs61.all (fun q => Nat.gcd (powMod 37 ((P61 - 1) / q) P61 + P61 - 1) P61 == 1)
        = true := by decide +kernel
    exact beq_iff_eq.1 (List.all_eq_true.1 hall q hq)

theorem P61_mod4 : P61 % 4 = 3 := by decide +kernel

/-- MonsterHash's modulus satisfies Theorem B's hypotheses, unconditionally. -/
theorem P61_good : Good P61 := good_of_prime P61_prime P61_mod4

/-- **Theorem B for MonsterHash's modulus `p = 2^61 - 1`.** For every nonzero
input difference of `bs_fold`, every output difference has at most `p`
solutions among the `p²` inputs, exactly `p` only at mirror pairs, and at most
6 otherwise.  The maximum differential probability is exactly `1/p`. -/
theorem monsterhash_fold_differential {a b a' b' : Fin P61} (hab : ¬(a = 0 ∧ b = 0))
    (L : List (Fin P61 × Fin P61)) (hL : L.Nodup) (hsol : ∀ z ∈ L, Sol a b a' b' z) :
    L.length ≤ P61 ∧ (L.length = P61 → Mirror a b a' b') ∧
      (¬Mirror a b a' b' → L.length ≤ 6) :=
  max_differential P61_good (by decide +kernel) hab L hL hsol

/-- …and the bound `p` is attained: e.g. Δ = Δ' = (1, 0) has exactly `p` solutions. -/
theorem monsterhash_fold_mirror_attained :
    ∃ L : List (Fin P61 × Fin P61), L.Nodup ∧ L.length = P61 ∧ ∀ z ∈ L, Sol 1 0 1 0 z := by
  have h1 : (1 : Fin P61) ≠ 0 := by decide +kernel
  obtain ⟨key, nd, len, _⟩ := mirror_x_count P61_good h1
  exact ⟨_, nd, len, fun z hz => (key z).2 hz⟩

end MonsterHash
