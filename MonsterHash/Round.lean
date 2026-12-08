/-
The MonsterHash round over a general modulus.

The state is the matrix [[a, b], [c, d]] over 𝔽_p.  One round follows v0.8's
`permute_v07`:

  1. the SL(2) step      s ↦ s · M
  2. the Feistel step    four rounds (L, R) ↦ (R, L + bsFold R)
  3. the cross-mix       a and c get 196883, 143 and the fold of (b, d);
                         b and d each go through one keyed XOR step
  4. the rotation        a ↦ a · ra,  d ↦ d · rd

A `Key p` holds everything a round key decides: the matrix M, the multipliers
ra and rd, and the two XOR steps.  v0.8 at p = 2^61 − 1 is one way of choosing
keys (`V08.lean`): its 61-bit rotations are multiplications by powers of 2
(Theorem A3) and its XOR steps are the repaired XOR (Theorem A2).

The theorems use two conditions on a key:

* `Key.Lin`: det M = 1, the top-right entry of M is nonzero, and ra · rd = 1.
  Nothing is assumed about the XOR steps, so the round as shipped qualifies.
* `Key.Valid`: `Key.Lin`, and both XOR steps are involutions for every mask.
  Then the round is a bijection (`round_injective`, `round_surjective`).

v0.8's way of reading the SL(2) matrix from a round key (`action`) is defined
here for every modulus; its top-right entry is nonzero once p > 65536.
-/
import MonsterHash.Fold

namespace MonsterHash.Round
open MonsterHash MonsterHash.Fold

set_option linter.unusedSectionVars false

/-- The state `(a, b, c, d)`, read as the matrix `[[a, b], [c, d]]`. -/
structure St (p : Nat) where
  a : Fin p
  b : Fin p
  c : Fin p
  d : Fin p
deriving DecidableEq, Repr

/-- A 2×2 matrix over `𝔽_p`. -/
structure Mat (p : Nat) where
  m00 : Fin p
  m01 : Fin p
  m10 : Fin p
  m11 : Fin p

variable {p : Nat} [NeZero p]

theorem St.ext' {s t : St p} (ha : s.a = t.a) (hb : s.b = t.b) (hc : s.c = t.c)
    (hd : s.d = t.d) : s = t := by
  cases s; cases t; simp_all

/-! ## Step 1: the SL(2) step -/

def Mat.mul (A B : Mat p) : Mat p :=
  ⟨A.m00 * B.m00 + A.m01 * B.m10, A.m00 * B.m01 + A.m01 * B.m11,
   A.m10 * B.m00 + A.m11 * B.m10, A.m10 * B.m01 + A.m11 * B.m11⟩

def Mat.det (A : Mat p) : Fin p := A.m00 * A.m11 - A.m01 * A.m10

/-- The adjugate; the inverse when `det = 1`. -/
def Mat.adj (A : Mat p) : Mat p := ⟨A.m11, -A.m01, -A.m10, A.m00⟩

/-- `_mat_mod(_mat_mul(state, action), mod)` -/
def sl2Step (M : Mat p) (s : St p) : St p :=
  ⟨s.a * M.m00 + s.b * M.m10, s.a * M.m01 + s.b * M.m11,
   s.c * M.m00 + s.d * M.m10, s.c * M.m01 + s.d * M.m11⟩

theorem sl2_left_inv (M : Mat p) (h : M.det = 1) (s : St p) :
    sl2Step M.adj (sl2Step M s) = s := by
  unfold Mat.det at h
  apply St.ext' <;> simp only [sl2Step, Mat.adj] <;> grind

theorem sl2_right_inv (M : Mat p) (h : M.det = 1) (s : St p) :
    sl2Step M (sl2Step M.adj s) = s := by
  unfold Mat.det at h
  apply St.ext' <;> simp only [sl2Step, Mat.adj] <;> grind

/-! ### v0.8's matrix, for any modulus -/

/-- `_s_power` -/
def sPow (n : Nat) : Mat p :=
  if n % 4 = 0 then ⟨1, 0, 0, 1⟩
  else if n % 4 = 1 then ⟨0, -1, 1, 0⟩
  else if n % 4 = 2 then ⟨-1, 0, 0, -1⟩
  else ⟨0, 1, -1, 0⟩

/-- `_t_power` -/
def tPow (n : Nat) : Mat p := ⟨1, Fin.ofNat p n, 0, 1⟩

/-- `action = S^s_exp · T^t_exp` with `s_exp`, `t_exp` read from the round key. -/
def action (rk : Nat) : Mat p := (sPow ((rk &&& 3) + 1)).mul (tPow (((rk >>> 2) &&& 0xFFFF) + 1))

theorem det_action (rk : Nat) : (action rk : Mat p).det = 1 := by
  unfold action sPow tPow Mat.mul Mat.det
  split
  · grind
  · split
    · grind
    · split <;> grind

/-- `S^n · T^t` has top-right entry `t`, `-1`, `-t` or `1`: nonzero when `t` is. -/
theorem sPow_mul_m01 (n : Nat) {t : Fin p} (h1 : (1 : Fin p) ≠ 0) (ht : t ≠ 0) :
    ((sPow n).mul ⟨1, t, 0, 1⟩ : Mat p).m01 ≠ 0 := by
  unfold sPow Mat.mul
  split
  · intro h; simp only at h; exact ht (by clear h1 ht; grind)
  · split
    · intro h; simp only at h; exact h1 (by clear h1 ht; grind)
    · split
      · intro h; simp only at h; exact ht (by clear h1 ht; grind)
      · intro h; simp only at h; exact h1 (by clear h1 ht; grind)

/-- For every round key the matrix's top-right entry is `±1` or `±t` with
`1 ≤ t ≤ 2^16`, so it is nonzero once `p > 2^16`. -/
theorem action_m01_ne_zero (hp : 65536 < p) (rk : Nat) : (action rk : Mat p).m01 ≠ 0 := by
  have h10 : (1 : Fin p) ≠ 0 := by
    intro h
    have hv := congrArg Fin.val h
    have : (1 : Fin p).val = 1 := by
      show 1 % p = 1
      exact Nat.mod_eq_of_lt (by omega)
    rw [this] at hv
    simp at hv
  have ht : Fin.ofNat p (((rk >>> 2) &&& 0xFFFF) + 1) ≠ 0 := by
    intro h
    have hv := congrArg Fin.val h
    rw [Fin.val_ofNat] at hv
    have hle : ((rk >>> 2) &&& 0xFFFF) ≤ 0xFFFF := Nat.and_le_right
    have hlt : ((rk >>> 2) &&& 0xFFFF) + 1 < p := by omega
    rw [Nat.mod_eq_of_lt hlt] at hv
    simp at hv
  exact sPow_mul_m01 _ h10 ht

/-! ## Step 2: the 4-round Feistel network with the fold as round function -/

def feistelRound (s : St p) : St p :=
  ⟨s.c, s.d, s.a + (bsFold s.c s.d).1, s.b + (bsFold s.c s.d).2⟩
def feistelRoundInv (s : St p) : St p :=
  ⟨s.c - (bsFold s.a s.b).1, s.d - (bsFold s.a s.b).2, s.a, s.b⟩

def feistel4 (s : St p) : St p := feistelRound (feistelRound (feistelRound (feistelRound s)))
def feistel4Inv (s : St p) : St p :=
  feistelRoundInv (feistelRoundInv (feistelRoundInv (feistelRoundInv s)))

theorem feistelRound_left_inv (s : St p) : feistelRoundInv (feistelRound s) = s := by
  apply St.ext' <;> simp only [feistelRound, feistelRoundInv] <;> grind

theorem feistelRound_right_inv (s : St p) : feistelRound (feistelRoundInv s) = s := by
  apply St.ext' <;> simp only [feistelRound, feistelRoundInv] <;> grind

theorem feistel4_left_inv (s : St p) : feistel4Inv (feistel4 s) = s := by
  simp only [feistel4, feistel4Inv, feistelRound_left_inv]

theorem feistel4_right_inv (s : St p) : feistel4 (feistel4Inv s) = s := by
  simp only [feistel4, feistel4Inv, feistelRound_right_inv]

/-! ## Round keys -/

/-- What a round key decides. -/
structure Key (p : Nat) where
  /-- the SL(2) step's matrix -/
  M : Mat p
  /-- the rotation's multiplier on `a` -/
  ra : Fin p
  /-- the rotation's multiplier on `d` -/
  rd : Fin p
  /-- the cross-mix's first XOR step, `b ↦ xb d b`, keyed by the old `d` -/
  xb : Fin p → Fin p → Fin p
  /-- the second, `d ↦ xd b' d`, keyed by the new `b'` -/
  xd : Fin p → Fin p → Fin p

/-- The key's linear part is sound: `det M = 1`, `M`'s top-right entry is nonzero,
and the rotation multipliers are inverse to each other. -/
structure Key.Lin (K : Key p) : Prop where
  det : K.M.det = 1
  m01 : K.M.m01 ≠ 0
  rot : K.ra * K.rd = 1

/-- …and both XOR steps are involutions for every mask, as the repaired XOR is. -/
structure Key.Valid (K : Key p) : Prop extends Key.Lin K where
  xb_invol : ∀ k b, K.xb k (K.xb k b) = b
  xd_invol : ∀ k d, K.xd k (K.xd k d) = d

theorem Key.Lin.ra_ne_zero [Modulus p] {K : Key p} (hK : K.Lin) : K.ra ≠ 0 := by
  intro h
  have := hK.rot
  rw [h] at this
  exact Modulus.one_ne_zero (p := p) (by grind)

/-! ## Step 3: the cross-mix -/

/-- `cross_mix_v07`, with the XOR steps taken from the key. -/
def crossMix (K : Key p) (s : St p) : St p :=
  let a' := s.a + s.c * 196883 + (bsFold s.b s.d).1
  let b' := K.xb s.d s.b
  let c' := s.c + a' * 143 + (bsFold s.b s.d).2
  let d' := K.xd b' s.d
  ⟨a', b', c', d'⟩

def crossMixInv (K : Key p) (s : St p) : St p :=
  let d := K.xd s.b s.d
  let b := K.xb d s.b
  let c := s.c - s.a * 143 - (bsFold b d).2
  let a := s.a - c * 196883 - (bsFold b d).1
  ⟨a, b, c, d⟩

theorem crossMix_left_inv {K : Key p} (hK : K.Valid) (s : St p) :
    crossMixInv K (crossMix K s) = s := by
  have hd : K.xd (K.xb s.d s.b) (K.xd (K.xb s.d s.b) s.d) = s.d := hK.xd_invol _ _
  have hb : K.xb s.d (K.xb s.d s.b) = s.b := hK.xb_invol _ _
  apply St.ext' <;> simp only [crossMix, crossMixInv, hd, hb] <;> grind

theorem crossMix_right_inv {K : Key p} (hK : K.Valid) (s : St p) :
    crossMix K (crossMixInv K s) = s := by
  have hd : K.xd s.b (K.xd s.b s.d) = s.d := hK.xd_invol _ _
  have hb : K.xb (K.xd s.b s.d) (K.xb (K.xd s.b s.d) s.b) = s.b := hK.xb_invol _ _
  apply St.ext' <;> simp only [crossMix, crossMixInv, hd, hb] <;> grind

/-! ## Step 4: the rotation, as multiplication -/

def rotStep (K : Key p) (s : St p) : St p := ⟨s.a * K.ra, s.b, s.c, s.d * K.rd⟩

def rotStepInv (K : Key p) (s : St p) : St p := ⟨s.a * K.rd, s.b, s.c, s.d * K.ra⟩

theorem rotStep_left_inv {K : Key p} (h : K.ra * K.rd = 1) (s : St p) :
    rotStepInv K (rotStep K s) = s := by
  apply St.ext' <;> simp only [rotStep, rotStepInv] <;> grind

theorem rotStep_right_inv {K : Key p} (h : K.ra * K.rd = 1) (s : St p) :
    rotStep K (rotStepInv K s) = s := by
  apply St.ext' <;> simp only [rotStep, rotStepInv] <;> grind

/-! ## The full round -/

/-- One round: `permute_v07` for the key `K`. -/
def round (K : Key p) (s : St p) : St p := rotStep K (crossMix K (feistel4 (sl2Step K.M s)))

def roundInv (K : Key p) (s : St p) : St p :=
  sl2Step K.M.adj (feistel4Inv (crossMixInv K (rotStepInv K s)))

theorem round_left_inv {K : Key p} (hK : K.Valid) (s : St p) : roundInv K (round K s) = s := by
  simp only [round, roundInv, rotStep_left_inv hK.rot, crossMix_left_inv hK, feistel4_left_inv,
    sl2_left_inv _ hK.det]

theorem round_right_inv {K : Key p} (hK : K.Valid) (s : St p) : round K (roundInv K s) = s := by
  simp only [round, roundInv, sl2_right_inv _ hK.det, feistel4_right_inv, crossMix_right_inv hK,
    rotStep_right_inv hK.rot]

/-- **Theorem A, any modulus.** For every valid key the round is injective… -/
theorem round_injective {K : Key p} (hK : K.Valid) {s t : St p} (h : round K s = round K t) :
    s = t := by
  rw [← round_left_inv hK s, ← round_left_inv hK t, h]

/-- …and surjective: a bijection of `(𝔽_p)^4`. -/
theorem round_surjective {K : Key p} (hK : K.Valid) (t : St p) : ∃ s, round K s = t :=
  ⟨roundInv K t, round_right_inv hK t⟩

end MonsterHash.Round
