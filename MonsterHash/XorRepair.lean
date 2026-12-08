/-
Theorem A, word level: the one-line repair of MonsterHash's XOR step.

In `cross_mix_v07` the shipped code computes `(b ^ X) % p` with `p = 2^61 - 1`.
For 61-bit words, `b ^ X` lands in `[0, 2^61)`, and exactly one input lands on
`2^61 - 1 = p`, which `% p` sends to 0 — the same image as `b = X`.  So the
shipped step is not injective whenever `X ≠ 0`.

The repair leaves that one input in place.  It is then an involution, hence a
bijection of `[0, p)`.  Everything here is stated for `q = 2^k - 1`, any `k`.
-/
import MonsterHash.Basic

namespace MonsterHash

/-- The repaired XOR step on `[0, q)`, `q = 2^k - 1`. -/
def xorRepair (q X b : Nat) : Nat := if b ^^^ X = q then b else b ^^^ X

/-- The shipped XOR step: Python `(b ^ X) % q`. -/
def xorShipped (q X b : Nat) : Nat := (b ^^^ X) % q

theorem xor_xor_cancel (b X : Nat) : b ^^^ X ^^^ X = b := by
  rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

/-- The repaired step maps `[0, q)` into `[0, q)`. -/
theorem xorRepair_lt {k X b : Nat} (hX : X < 2 ^ k) (hb : b < 2 ^ k - 1) :
    xorRepair (2 ^ k - 1) X b < 2 ^ k - 1 := by
  unfold xorRepair
  split
  · exact hb
  · rename_i h
    have := Nat.xor_lt_two_pow (n := k) (x := b) (y := X) (by omega) hX
    omega

/-- **Theorem A (word level).** The repaired step is an involution of `[0, q)`. -/
theorem xorRepair_involutive {k X b : Nat} (_hX : X < 2 ^ k) (hb : b < 2 ^ k - 1) :
    xorRepair (2 ^ k - 1) X (xorRepair (2 ^ k - 1) X b) = b := by
  unfold xorRepair
  by_cases h : b ^^^ X = 2 ^ k - 1
  · simp [h]
  · have hb' : b ≠ 2 ^ k - 1 := by omega
    simp [h, xor_xor_cancel, hb']

theorem xorRepair_injective {k X b₁ b₂ : Nat} (hX : X < 2 ^ k)
    (h₁ : b₁ < 2 ^ k - 1) (h₂ : b₂ < 2 ^ k - 1)
    (h : xorRepair (2 ^ k - 1) X b₁ = xorRepair (2 ^ k - 1) X b₂) : b₁ = b₂ := by
  rw [← xorRepair_involutive hX h₁, ← xorRepair_involutive hX h₂, h]

theorem xorRepair_surjective {k X c : Nat} (hX : X < 2 ^ k) (hc : c < 2 ^ k - 1) :
    ∃ b, b < 2 ^ k - 1 ∧ xorRepair (2 ^ k - 1) X b = c :=
  ⟨_, xorRepair_lt hX hc, xorRepair_involutive hX hc⟩

/-- **The shipped step collides** for every key word `0 < X < q`:
`X` and `q ⊕ X` are distinct inputs in `[0, q)` with the same output, 0. -/
theorem xorShipped_collision {k X : Nat} (hX0 : 0 < X) (hX : X < 2 ^ k - 1) :
    let q := 2 ^ k - 1
    X < q ∧ (q ^^^ X) < q ∧ X ≠ (q ^^^ X) ∧
    xorShipped q X X = 0 ∧ xorShipped q X (q ^^^ X) = 0 := by
  intro q
  have hq : q < 2 ^ k := by omega
  have hlt : q ^^^ X < 2 ^ k := Nat.xor_lt_two_pow hq (by omega)
  have hne_q : q ^^^ X ≠ q := by
    intro h
    have : q ^^^ X ^^^ q = q ^^^ q := by rw [h]
    rw [Nat.xor_comm q X, xor_xor_cancel, Nat.xor_self] at this
    omega
  refine ⟨hX, by omega, ?_, ?_, ?_⟩
  · intro h
    have : X ^^^ X = q ^^^ X ^^^ X := by rw [← h]
    rw [Nat.xor_self, xor_xor_cancel] at this
    omega
  · simp [xorShipped, Nat.xor_self]
  · simp [xorShipped, xor_xor_cancel, Nat.mod_self]

end MonsterHash
