/-
Theorem A, round level: MonsterHash v0.8's round `permute_v07` at p = 2^61 − 1,
modelled line by line, and the same round as an instance of the general one in
`Round.lean`.

The model follows `permute_v07` in monster_hash_v08.py:
  1. state · (S^s T^t)                      (SL(2,ℤ) action, mod p)
  2. four Feistel rounds  (L,R) ↦ (R, L + bs_fold(R))
  3. cross_mix_v07 (with the repaired XOR, or exactly as shipped)
  4. a ↦ rotl61(a, shift),  d ↦ rotl61(d, 61 - shift)

The 61-bit rotation is multiplication by 2^shift mod p (`rotl61_mul`, Theorem
A3), so `permute rk` is the general round at the key `key rk` (`permute_eq`).
With the repaired XOR that key is valid, so the round is a bijection (Theorem
A4).  The round as shipped is the general round at `keyShipped rk`, whose XOR
steps are not injective; two explicit states collide (Theorem A5, checked by the
kernel).
-/
import MonsterHash.Round
import MonsterHash.M61
import MonsterHash.XorRepair

namespace MonsterHash.V08
open MonsterHash MonsterHash.Fold
open MonsterHash.Round (St St.ext' Mat sl2Step action det_action action_m01_ne_zero feistel4 Key)

abbrev F := Fin P61

/-! ## Step 3: the cross-mix, shipped and repaired -/

/-- Shipped: Python `(b ^ X) % mod`. -/
def xorS (X : Nat) (b : F) : F := Fin.ofNat P61 (b.val ^^^ X)

/-- Repaired XOR (Theorem A, word level). -/
def xorR (X : Nat) (b : F) : F := Fin.ofNat P61 (xorRepair P61 X b.val)

theorem P61_two_pow : P61 = 2 ^ 61 - 1 := P61_eq

theorem val_lt_P61 (x : F) : x.val < 2 ^ 61 - 1 := x.isLt

theorem val_lt61 (x : F) : x.val < 2 ^ 61 := by have := val_lt_P61 x; omega

theorem xorR_val (X : Nat) (hX : X < 2 ^ 61) (b : F) : (xorR X b).val = xorRepair P61 X b.val := by
  unfold xorR
  rw [Fin.val_ofNat]
  apply Nat.mod_eq_of_lt
  exact xorRepair_lt (k := 61) hX (val_lt_P61 b)

theorem xorR_invol (X : Nat) (hX : X < 2 ^ 61) (b : F) : xorR X (xorR X b) = b := by
  have h := xorR_val X hX b
  have hinv : xorRepair P61 X (xorRepair P61 X b.val) = b.val :=
    xorRepair_involutive (k := 61) hX (val_lt_P61 b)
  unfold xorR at h ⊢
  rw [h, hinv, ofNat_val]

theorem mod_P61_lt (n : Nat) : n % P61 < 2 ^ 61 := by
  have h : n % P61 < P61 := Nat.mod_lt n (by decide)
  have h2 : P61 < 2 ^ 61 := by decide
  omega

/-- `cross_mix_v07` with the repaired XOR. -/
def crossMix (s : St P61) : St P61 :=
  let a' := s.a + s.c * 196883 + (bsFold s.b s.d).1
  let b' := xorR ((s.d.val * 744) % P61) s.b
  let c' := s.c + a' * 143 + (bsFold s.b s.d).2
  let d' := xorR ((b'.val * 168) % P61) s.d
  ⟨a', b', c', d'⟩

/-- `cross_mix_v07` exactly as shipped. -/
def crossMixShipped (s : St P61) : St P61 :=
  let a' := s.a + s.c * 196883 + (bsFold s.b s.d).1
  let b' := xorS ((s.d.val * 744) % P61) s.b
  let c' := s.c + a' * 143 + (bsFold s.b s.d).2
  let d' := xorS ((b'.val * 168) % P61) s.d
  ⟨a', b', c', d'⟩

/-! ## Step 4: the rotations are multiplications by powers of 2 -/

/-- Python: `((x << s) | (x >> (61 - s))) & ((1 << 61) - 1)`. -/
def rotl61 (x s : Nat) : Nat := ((x <<< s) ||| (x >>> (61 - s))) &&& (2 ^ 61 - 1)

theorem rotl61_eq (x s : Nat) (hx : x < 2 ^ 61) (hs : s ≤ 61) :
    rotl61 x s = (x % 2 ^ (61 - s)) * 2 ^ s + x / 2 ^ (61 - s) := by
  unfold rotl61
  have ht : 2 ^ 61 = 2 ^ (61 - s) * 2 ^ s := by rw [← Nat.pow_add]; congr 1; omega
  have hlt : x / 2 ^ (61 - s) < 2 ^ s := by
    apply Nat.div_lt_of_lt_mul; rw [← ht]; exact hx
  have hlt61 : x / 2 ^ (61 - s) < 2 ^ 61 := by
    have : 2 ^ s ≤ 2 ^ 61 := Nat.pow_le_pow_right (by decide) hs
    omega
  rw [Nat.and_or_distrib_right, Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod,
    Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt hlt61, ht,
    Nat.mul_mod_mul_right, ← Nat.shiftLeft_eq]
  exact (Nat.shiftLeft_add_eq_or_of_lt hlt _).symm

/-- **The 61-bit rotation is multiplication by `2^s` modulo `p = 2^61 - 1`.** -/
theorem rotl61_mul (x s : Nat) (hx : x < 2 ^ 61) (hs : s ≤ 61) :
    Fin.ofNat P61 (rotl61 x s) = Fin.ofNat P61 x * Fin.ofNat P61 (2 ^ s) := by
  rw [rotl61_eq x s hx hs]
  have hTS : Fin.ofNat P61 (2 ^ (61 - s)) * Fin.ofNat P61 (2 ^ s) = 1 := by
    rw [← ofNat_mul, ← Nat.pow_add, show 61 - s + s = 61 by omega]
    decide +kernel
  have hx' : Fin.ofNat P61 x =
      Fin.ofNat P61 (x / 2 ^ (61 - s)) * Fin.ofNat P61 (2 ^ (61 - s)) +
        Fin.ofNat P61 (x % 2 ^ (61 - s)) := by
    rw [← ofNat_mul, ← ofNat_add, Nat.div_add_mod']
  rw [ofNat_add, ofNat_mul, hx']
  grind

/-- The rotation amount, `(round_key >> 18) % 53 + 5`, always in `[5, 57]`. -/
def shiftOf (rk : Nat) : Nat := (rk >>> 18) % 53 + 5

theorem shiftOf_le (rk : Nat) : shiftOf rk ≤ 61 := by unfold shiftOf; omega

def rotStep (rk : Nat) (s : St P61) : St P61 :=
  ⟨Fin.ofNat P61 (rotl61 s.a.val (shiftOf rk)), s.b, s.c,
   Fin.ofNat P61 (rotl61 s.d.val (61 - shiftOf rk))⟩

/-! ## The round, line by line -/

/-- `permute_v07` with the repaired XOR. -/
def permute (rk : Nat) (s : St P61) : St P61 :=
  rotStep rk (crossMix (feistel4 (sl2Step (action rk) s)))

/-- `permute_v07` exactly as shipped in v0.8. -/
def permuteShipped (rk : Nat) (s : St P61) : St P61 :=
  rotStep rk (crossMixShipped (feistel4 (sl2Step (action rk) s)))

/-! ## The same round as an instance of the general one -/

/-- The key that round key `rk` gives, with the repaired XOR. -/
def key (rk : Nat) : Key P61 where
  M := action rk
  ra := Fin.ofNat P61 (2 ^ shiftOf rk)
  rd := Fin.ofNat P61 (2 ^ (61 - shiftOf rk))
  xb := fun d b => xorR ((d.val * 744) % P61) b
  xd := fun b d => xorR ((b.val * 168) % P61) d

/-- The key as shipped: the same, with the shipped XOR. -/
def keyShipped (rk : Nat) : Key P61 where
  M := action rk
  ra := Fin.ofNat P61 (2 ^ shiftOf rk)
  rd := Fin.ofNat P61 (2 ^ (61 - shiftOf rk))
  xb := fun d b => xorS ((d.val * 744) % P61) b
  xd := fun b d => xorS ((b.val * 168) % P61) d

theorem pow2_mul (s : Nat) (hs : s ≤ 61) :
    Fin.ofNat P61 (2 ^ s) * Fin.ofNat P61 (2 ^ (61 - s)) = 1 := by
  rw [← ofNat_mul, ← Nat.pow_add, show s + (61 - s) = 61 by omega]; decide +kernel

theorem key_lin (rk : Nat) : (key rk).Lin where
  det := det_action rk
  m01 := action_m01_ne_zero (by decide) rk
  rot := pow2_mul _ (shiftOf_le rk)

theorem keyShipped_lin (rk : Nat) : (keyShipped rk).Lin where
  det := det_action rk
  m01 := action_m01_ne_zero (by decide) rk
  rot := pow2_mul _ (shiftOf_le rk)

/-- With the repaired XOR the key is valid. -/
theorem key_valid (rk : Nat) : (key rk).Valid where
  toLin := key_lin rk
  xb_invol := fun _ b => xorR_invol _ (mod_P61_lt _) b
  xd_invol := fun _ d => xorR_invol _ (mod_P61_lt _) d

theorem rotStep_eq (rk : Nat) (s : St P61) : rotStep rk s = Round.rotStep (key rk) s := by
  have h := shiftOf_le rk
  apply St.ext' <;> simp only [rotStep, Round.rotStep, key]
  · rw [rotl61_mul _ _ (val_lt61 _) h, ofNat_val]
  · rw [rotl61_mul _ _ (val_lt61 _) (by omega), ofNat_val]

/-- The line-by-line round is the general round at `key rk`. -/
theorem permute_eq (rk : Nat) (s : St P61) : permute rk s = Round.round (key rk) s := by
  unfold permute Round.round
  rw [rotStep_eq]
  rfl

/-- The round as shipped is the general round at `keyShipped rk`. -/
theorem permuteShipped_eq (rk : Nat) (s : St P61) :
    permuteShipped rk s = Round.round (keyShipped rk) s := by
  unfold permuteShipped Round.round
  rw [rotStep_eq]
  rfl

/-- **Theorem A.** For every round key, the repaired round is injective… -/
theorem permute_injective (rk : Nat) {s t : St P61} (h : permute rk s = permute rk t) : s = t := by
  rw [permute_eq, permute_eq] at h
  exact Round.round_injective (key_valid rk) h

/-- …and surjective: a bijection of `(𝔽_p)^4`. -/
theorem permute_surjective (rk : Nat) (t : St P61) : ∃ s, permute rk s = t := by
  obtain ⟨s, hs⟩ := Round.round_surjective (key_valid rk) t
  exact ⟨s, by rw [permute_eq]; exact hs⟩

/-! ## The shipped round is not injective -/

def collA : St P61 :=
  ⟨1797382854976099543, 476146598401002283, 1333692984920097793, 968673062357527140⟩
def collB : St P61 :=
  ⟨913993858214833851, 1468369241531741808, 1662954876353026157, 825484710275991906⟩

/-- Two different states that the shipped v0.8 round maps to the same output,
for round key `0x58b90bfbea0f` (= round constant 0).  Checked by the kernel. -/
theorem shipped_round_collision :
    collA ≠ collB ∧ permuteShipped 0x58b90bfbea0f collA = permuteShipped 0x58b90bfbea0f collB := by
  decide +kernel

end MonsterHash.V08
