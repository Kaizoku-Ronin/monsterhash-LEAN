/-
Theorems C–G at the two moduli that matter.

Theorems C–G (`Shortcut`, `TwoRounds`, `RightPairs`, `CrossMix`, `TheoremG`) are proved for
every modulus with `Modulus p` — every prime p ≡ 3 (mod 4) with p ≥ 7 (`modulus_of_prime`) —
and every round key `K : Key p` meeting the stated conditions (`Key.Lin`, `Key.Valid`).  This
file instantiates them twice.

* p = 2^61 − 1, MonsterHash v0.8 as built.  Its keys are `V08.key rk` (repaired XOR, valid)
  and `V08.keyShipped rk` (as shipped, linear part sound), and `V08.permute_eq` identifies
  the general round at `V08.key rk` with the line-by-line model of `permute_v07`.

* p = 2^127 − 1, for every key meeting the conditions, and in particular for the 127-bit
  port of v0.8's round (`key127`): v0.8's SL(2) matrices, rotation by s ≤ 127 bits and the
  repaired XOR at 127 bits.  A k-bit rotation is multiplication by 2^s modulo 2^k − 1 for
  every k (`rotl_mul`), and the repaired XOR is an involution for every 2^k − 1 (Theorem A2),
  so `key127` is valid for every round key and every rotation amount.
-/
import MonsterHash.TheoremG
import MonsterHash.Hash
import MonsterHash.M127

namespace MonsterHash.Instances
open MonsterHash MonsterHash.Fold MonsterHash.Round MonsterHash.Shortcut MonsterHash.TwoRounds
  MonsterHash.RightPairs MonsterHash.CrossMix MonsterHash.ThroughXM MonsterHash.TheoremG

/-! ## The moduli -/

instance modulus61 : Modulus P61 := modulus_of_prime P61_prime P61_mod4 (by decide)

instance modulus127 : Modulus P127 := modulus_of_prime P127_prime P127_mod4 (by decide)

/-! ## MonsterHash v0.8, p = 2^61 − 1 -/

/-- **Theorem C for v0.8.** For every round key, the closed-form states `S = sl2⁻¹(T0 α w d₁)`
satisfy `permute(S + Δin) = permute(S) + (outA, 0, outC, 0)`, for the repaired round and for
the round as shipped. -/
theorem v08_shortcut (rk : Nat) (α w d₁ : Fin P61) (hw : 4 * w * w = α * α - 2) :
    let S := sl2Step (action rk).adj (T0 α w d₁)
    V08.permute rk (add S (dIn (V08.key rk) α)) =
        dx (V08.permute rk S) (outA (V08.key rk) α) (outC α) ∧
      V08.permuteShipped rk (add S (dIn (V08.key rk) α)) =
        dx (V08.permuteShipped rk S) (outA (V08.key rk) α) (outC α) := by
  intro S
  rw [V08.permute_eq, V08.permute_eq, V08.permuteShipped_eq, V08.permuteShipped_eq]
  exact ⟨shortcut (V08.key rk) (det_action rk) α w d₁ hw,
    shortcut (V08.keyShipped rk) (det_action rk) α w d₁ hw⟩

/-- Round 0 of hashing "abc": block `0x6162638000000000`, round constant 0. -/
def rkAbc : Nat := Hash.deriveRoundKey (Hash.RC.getD 0 0) 0 0x6162638000000000

theorem rkAbc_eq : rkAbc = 0x4a447914bcabf064 := by decide +kernel

def S₀ : St P61 :=
  ⟨54043195528399312, 639511147086610431, 2017612633061962040, 1585267068834414591⟩
def S₁ : St P61 :=
  ⟨54043195528496119, 1792432651693457408, 2017612633061962040, 1585267068834414591⟩

/-- Two explicit states, one round of the real hash (repaired and as shipped):
their outputs differ by exactly `(7257919488, 0, 126694644, 0)`.  For random
pairs with this input difference that happens with probability about 2⁻¹⁸². -/
theorem abc_round0_pair :
    V08.permute rkAbc S₁ = dx (V08.permute rkAbc S₀) 7257919488 126694644 ∧
    V08.permuteShipped rkAbc S₁ = dx (V08.permuteShipped rkAbc S₀) 7257919488 126694644 := by
  decide +kernel

/-- **Theorem D for v0.8**, repaired round. -/
theorem v08_two_rounds_noncopies (rk₁ rk₂ : Nat) (S S' : St P61) (hne : S ≠ S')
    (h1 : xorFree (feistel4 (sl2Step (action rk₁) S)) (feistel4 (sl2Step (action rk₁) S')))
    (h2 : xorFree (feistel4 (sl2Step (action rk₂) (V08.permute rk₁ S)))
      (feistel4 (sl2Step (action rk₂) (V08.permute rk₁ S')))) :
    2 ≤ nonCopies (sl2Step (action rk₂) (V08.permute rk₁ S))
      (sl2Step (action rk₂) (V08.permute rk₁ S')) := by
  rw [V08.permute_eq, V08.permute_eq] at h2 ⊢
  exact two_rounds_noncopies (V08.key rk₁) (V08.key rk₂) (V08.key_lin rk₁) (V08.key_lin rk₂)
    S S' hne h1 h2

/-- **Theorem D for v0.8**, round as shipped. -/
theorem v08_two_rounds_noncopies_shipped (rk₁ rk₂ : Nat) (S S' : St P61) (hne : S ≠ S')
    (h1 : xorFree (feistel4 (sl2Step (action rk₁) S)) (feistel4 (sl2Step (action rk₁) S')))
    (h2 : xorFree (feistel4 (sl2Step (action rk₂) (V08.permuteShipped rk₁ S)))
      (feistel4 (sl2Step (action rk₂) (V08.permuteShipped rk₁ S')))) :
    2 ≤ nonCopies (sl2Step (action rk₂) (V08.permuteShipped rk₁ S))
      (sl2Step (action rk₂) (V08.permuteShipped rk₁ S')) := by
  rw [V08.permuteShipped_eq, V08.permuteShipped_eq] at h2 ⊢
  exact two_rounds_noncopies (V08.keyShipped rk₁) (V08.keyShipped rk₂) (V08.keyShipped_lin rk₁)
    (V08.keyShipped_lin rk₂) S S' hne h1 h2

/-- **Theorem E for v0.8.** -/
theorem v08_two_round_right_pairs (rk₁ rk₂ : Nat) (Δ Δ₂ : St P61) (hΔ : Δ ≠ ⟨0, 0, 0, 0⟩)
    (e₀ e₁ e₂ e₃ : Fin P61 × Fin P61) :
    AtMost (TwoRoundRP (V08.key rk₁) (V08.key rk₂) Δ Δ₂ e₀ e₁ e₂ e₃) 36 :=
  two_round_right_pairs _ _ (V08.key_valid rk₁) (V08.key_lin rk₂) Δ Δ₂ hΔ e₀ e₁ e₂ e₃

/-- **Theorem F for v0.8.** -/
theorem v08_twin_round_bound (rk : Nat) (α : Fin P61) (hα : α ≠ 0) (e₄ : Fin P61 × Fin P61) :
    AtMost (fun S => FollowsXM (twin α) e₄ (sl2Step (action rk) S)) 4 :=
  twin_round_bound (V08.key rk) (V08.key_lin rk) α hα e₄

theorem v08_two_round_cost (rk₁ rk₂ : Nat) (S S' : St P61) (hne : S ≠ S') :
    7 ≤ roundCost (sl2Step (action rk₁) S) (sl2Step (action rk₁) S') +
      roundCost (sl2Step (action rk₂) (V08.permute rk₁ S))
        (sl2Step (action rk₂) (V08.permute rk₁ S')) := by
  rw [V08.permute_eq, V08.permute_eq]
  exact two_round_cost (V08.key rk₁) (V08.key rk₂) (V08.key_valid rk₁) (V08.key_lin rk₂) S S' hne

/-- **Theorem G for v0.8.** -/
theorem v08_two_round_bound (rk₁ rk₂ : Nat) (Δ : St P61) (hΔ : Δ ≠ ⟨0, 0, 0, 0⟩)
    (τ₁ τ₂ : Trail P61) (e₄ e₄' : Fin P61 × Fin P61) :
    AtMost (TwoRoundTrail (V08.key rk₁) (V08.key rk₂) Δ τ₁ e₄ τ₂ e₄') 1536 :=
  two_round_bound _ _ (V08.key_valid rk₁) (V08.key_lin rk₂) Δ hΔ τ₁ τ₂ e₄ e₄'

/-! ## p = 2^127 − 1 -/

/-! ### A k-bit rotation is multiplication by a power of 2, for every k -/

/-- `((x << s) | (x >> (k - s))) & ((1 << k) - 1)` -/
def rotl (k x s : Nat) : Nat := ((x <<< s) ||| (x >>> (k - s))) &&& (2 ^ k - 1)

theorem rotl_eq (k x s : Nat) (hx : x < 2 ^ k) (hs : s ≤ k) :
    rotl k x s = (x % 2 ^ (k - s)) * 2 ^ s + x / 2 ^ (k - s) := by
  unfold rotl
  have ht : 2 ^ k = 2 ^ (k - s) * 2 ^ s := by rw [← Nat.pow_add]; congr 1; omega
  have hlt : x / 2 ^ (k - s) < 2 ^ s := by
    apply Nat.div_lt_of_lt_mul; rw [← ht]; exact hx
  have hltk : x / 2 ^ (k - s) < 2 ^ k := by
    have : 2 ^ s ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hs
    omega
  rw [Nat.and_or_distrib_right, Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod,
    Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt hltk, ht,
    Nat.mul_mod_mul_right, ← Nat.shiftLeft_eq]
  exact (Nat.shiftLeft_add_eq_or_of_lt hlt _).symm

/-- `2^k ≡ 1 (mod 2^k − 1)`. -/
theorem ofNat_two_pow (k : Nat) [NeZero (2 ^ k - 1)] (hk : 2 ≤ k) :
    Fin.ofNat (2 ^ k - 1) (2 ^ k) = 1 := by
  have h4 : 4 ≤ 2 ^ k := by
    have := Nat.pow_le_pow_right (show 2 > 0 by decide) hk
    simpa using this
  apply Fin.ext
  rw [Fin.val_ofNat, Nat.mod_eq_sub_mod (by omega : 2 ^ k ≥ 2 ^ k - 1),
    show 2 ^ k - (2 ^ k - 1) = 1 by omega]
  rfl

/-- **Theorem A3 for every word size.** The `k`-bit rotation by `s` is multiplication by `2^s`
modulo `2^k − 1`. -/
theorem rotl_mul (k : Nat) [NeZero (2 ^ k - 1)] (hk : 2 ≤ k) (x s : Nat) (hx : x < 2 ^ k)
    (hs : s ≤ k) :
    Fin.ofNat (2 ^ k - 1) (rotl k x s) = Fin.ofNat (2 ^ k - 1) x * Fin.ofNat (2 ^ k - 1) (2 ^ s) := by
  rw [rotl_eq k x s hx hs]
  have hTS : Fin.ofNat (2 ^ k - 1) (2 ^ (k - s)) * Fin.ofNat (2 ^ k - 1) (2 ^ s) = 1 := by
    rw [← ofNat_mul, ← Nat.pow_add, show k - s + s = k by omega]
    exact ofNat_two_pow k hk
  have hx' : Fin.ofNat (2 ^ k - 1) x =
      Fin.ofNat (2 ^ k - 1) (x / 2 ^ (k - s)) * Fin.ofNat (2 ^ k - 1) (2 ^ (k - s)) +
        Fin.ofNat (2 ^ k - 1) (x % 2 ^ (k - s)) := by
    rw [← ofNat_mul, ← ofNat_add, Nat.div_add_mod']
  rw [ofNat_add, ofNat_mul, hx']
  grind

/-! ### The 127-bit port of v0.8's round -/

/-- The repaired XOR at 127 bits. -/
def xorR127 (X : Nat) (b : Fin P127) : Fin P127 := Fin.ofNat P127 (xorRepair P127 X b.val)

theorem xorR127_invol (X : Nat) (hX : X < 2 ^ 127) (b : Fin P127) : xorR127 X (xorR127 X b) = b := by
  have hb : b.val < 2 ^ 127 - 1 := b.isLt
  have hlt : xorRepair P127 X b.val < P127 := xorRepair_lt (k := 127) hX hb
  unfold xorR127
  rw [Fin.val_ofNat, Nat.mod_eq_of_lt hlt, xorRepair_involutive (k := 127) hX hb, ofNat_val]

theorem mod_P127_lt (n : Nat) : n % P127 < 2 ^ 127 := by
  have h : n % P127 < P127 := Nat.mod_lt n (by decide)
  have h2 : P127 < 2 ^ 127 := by decide
  omega

/-- v0.8's round carried over to p = 2^127 − 1: the SL(2) matrix that v0.8 reads from round
key `rk`, rotation by `s` bits (multiplication by `2^s`, `rotl_mul`), and the repaired XOR at
127 bits with v0.8's masks `744·d` and `168·b'`. -/
def key127 (rk s : Nat) : Key P127 where
  M := action rk
  ra := Fin.ofNat P127 (2 ^ s)
  rd := Fin.ofNat P127 (2 ^ (127 - s))
  xb := fun d b => xorR127 ((d.val * 744) % P127) b
  xd := fun b d => xorR127 ((b.val * 168) % P127) d

/-- Every such key is valid, whatever the round key and rotation amount. -/
theorem key127_valid (rk s : Nat) (hs : s ≤ 127) : (key127 rk s).Valid where
  det := det_action rk
  m01 := action_m01_ne_zero (by decide) rk
  rot := by
    show Fin.ofNat P127 (2 ^ s) * Fin.ofNat P127 (2 ^ (127 - s)) = 1
    rw [← ofNat_mul, ← Nat.pow_add, show s + (127 - s) = 127 by omega]
    decide +kernel
  xb_invol := fun _ b => xorR127_invol _ (mod_P127_lt _) b
  xd_invol := fun _ d => xorR127_invol _ (mod_P127_lt _) d

/-- **Theorem A at 2^127 − 1.** The 127-bit round is a bijection for every key. -/
theorem m127_round_bijective (rk s : Nat) (hs : s ≤ 127) :
    (∀ x y : St P127, round (key127 rk s) x = round (key127 rk s) y → x = y) ∧
      ∀ y : St P127, ∃ x, round (key127 rk s) x = y :=
  ⟨fun _ _ h => round_injective (key127_valid rk s hs) h,
   fun y => round_surjective (key127_valid rk s hs) y⟩

/-- **Theorem C at 2^127 − 1**, for every key whose matrix has determinant 1. -/
theorem m127_shortcut (K : Key P127) (hdet : K.M.det = 1) (α w d₁ : Fin P127)
    (hw : 4 * w * w = α * α - 2) :
    let S := sl2Step K.M.adj (T0 α w d₁)
    round K (add S (dIn K α)) = dx (round K S) (outA K α) (outC α) :=
  shortcut K hdet α w d₁ hw

/-- **Theorem D at 2^127 − 1.** -/
theorem m127_two_rounds_noncopies (K₁ K₂ : Key P127) (hK₁ : K₁.Lin) (hK₂ : K₂.Lin)
    (S S' : St P127) (hne : S ≠ S')
    (h1 : xorFree (feistel4 (sl2Step K₁.M S)) (feistel4 (sl2Step K₁.M S')))
    (h2 : xorFree (feistel4 (sl2Step K₂.M (round K₁ S))) (feistel4 (sl2Step K₂.M (round K₁ S')))) :
    2 ≤ nonCopies (sl2Step K₂.M (round K₁ S)) (sl2Step K₂.M (round K₁ S')) :=
  two_rounds_noncopies K₁ K₂ hK₁ hK₂ S S' hne h1 h2

/-- **Theorem E at 2^127 − 1.** -/
theorem m127_two_round_right_pairs (K₁ K₂ : Key P127) (hK₁ : K₁.Valid) (hK₂ : K₂.Lin)
    (Δ Δ₂ : St P127) (hΔ : Δ ≠ ⟨0, 0, 0, 0⟩) (e₀ e₁ e₂ e₃ : Fin P127 × Fin P127) :
    AtMost (TwoRoundRP K₁ K₂ Δ Δ₂ e₀ e₁ e₂ e₃) 36 :=
  two_round_right_pairs K₁ K₂ hK₁ hK₂ Δ Δ₂ hΔ e₀ e₁ e₂ e₃

/-- **Theorem F at 2^127 − 1.** -/
theorem m127_twin_round_bound (K : Key P127) (hK : K.Lin) (α : Fin P127) (hα : α ≠ 0)
    (e₄ : Fin P127 × Fin P127) :
    AtMost (fun S => FollowsXM (twin α) e₄ (sl2Step K.M S)) 4 :=
  twin_round_bound K hK α hα e₄

theorem m127_two_round_cost (K₁ K₂ : Key P127) (hK₁ : K₁.Valid) (hK₂ : K₂.Lin) (S S' : St P127)
    (hne : S ≠ S') :
    7 ≤ roundCost (sl2Step K₁.M S) (sl2Step K₁.M S') +
      roundCost (sl2Step K₂.M (round K₁ S)) (sl2Step K₂.M (round K₁ S')) :=
  two_round_cost K₁ K₂ hK₁ hK₂ S S' hne

/-- **Theorem G at 2^127 − 1.** Every two-round trail has at most 1536 right pairs among the
p⁴ ≈ 2⁵⁰⁸ states: probability at most about 2⁻⁴⁹⁷. -/
theorem m127_two_round_bound (K₁ K₂ : Key P127) (hK₁ : K₁.Valid) (hK₂ : K₂.Lin) (Δ : St P127)
    (hΔ : Δ ≠ ⟨0, 0, 0, 0⟩) (τ₁ τ₂ : Trail P127) (e₄ e₄' : Fin P127 × Fin P127) :
    AtMost (TwoRoundTrail K₁ K₂ Δ τ₁ e₄ τ₂ e₄') 1536 :=
  two_round_bound K₁ K₂ hK₁ hK₂ Δ hΔ τ₁ τ₂ e₄ e₄'

end MonsterHash.Instances
