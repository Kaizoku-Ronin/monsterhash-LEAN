/-
MonsterHash-521, draft of 7 December 2026: the high-security tier, a true sponge over
p = 2^521 − 1.

The construction is v1.0's (`V10.lean`) with the larger field.  The state is four field
elements (a, b, c, d); the rate is (a, b) and the capacity (c, d), 1042 bits.  Every block goes
through the same permutation `perm`: 29 rounds of v0.8's round, carried to 521-bit words, under
29 fixed round keys derived exactly as v1.0's.  29 rounds is v1.0's round-count rule at a 2²⁵⁶
target (`experiments/round_count/e6_tier521.py`).  The digest is 64 bytes, or 32 as an option;
its length sits in the capacity of the initial state.  `reference/monsterhash_521.py` is the
reference implementation; its test vectors are checked in `KAT521.lean`.

* `key_valid`: every round key is valid, so every theorem of `Tier521.lean` holds for every
  round of the permutation: Theorems A–K at 2^521 − 1 (`round_no_hyperplane`, `round_no_plane`,
  `round_no_line`).
* `rk_eq_derive`: the round keys are v0.8's `derive_round_key` with the message block 0.
* `roundBits_eq`: round `i` computed with bit rotations, as an implementation computes it, is
  the general round at `key i`.
* `perm_injective`, `perm_surjective`: the permutation is a bijection.
* `decode_encode`, `encode_ne_nil`, `encode_last_ne_zero`: the padding is sponge-compliant.
* `IV_inj`: the two digest lengths start from different states.
* `perm_trail_bound`: every differential trail through the whole permutation has at most 1536
  right pairs among the p⁴ ≈ 2²⁰⁸⁴ inputs.
-/
import MonsterHash.V10
import MonsterHash.Tier521

namespace MonsterHash.V521
open MonsterHash MonsterHash.Fold MonsterHash.Shortcut MonsterHash.RightPairs
  MonsterHash.CrossMix MonsterHash.TheoremG MonsterHash.Instances MonsterHash.Tier521
open MonsterHash.Round (St St.ext' Key sl2Step feistel4 round round_injective round_surjective)
open MonsterHash.V10 (rk leNum leBytes leBytes_leNum leNum_lt leNum_eq_zero unpad dropWhile_zeros)
open MonsterHash.Shape (NZ dot Indep pl ln val_ofNat_lt)

set_option exponentiation.threshold 1024
set_option maxRecDepth 8000

/-! ## Round keys -/

/-- Rounds per permutation call, set by `experiments/round_count/e6_tier521.py`. -/
def R : Nat := 29

/-- The rotation amount of round `i`, in `[5, 516]`.  The round keys `rk i` are v1.0's. -/
def shift (i : Nat) : Nat := (rk i >>> 18) % 512 + 5

theorem shift_le (i : Nat) : shift i ≤ 516 := by
  unfold shift
  have := Nat.mod_lt (rk i >>> 18) (show 512 > 0 by decide)
  omega

/-- The key of round `i`: v0.8's SL(2) matrix for `rk i`, rotation by `shift i` bits, and the
repaired XOR at 521 bits with v0.8's masks. -/
def key (i : Nat) : Key P521 := key521 (rk i) (shift i)

/-- **Every round key is valid.** -/
theorem key_valid (i : Nat) : (key i).Valid :=
  key521_valid _ _ (by have := shift_le i; omega)

/-- The round keys are v0.8's `derive_round_key` with the message block set to 0. -/
theorem rk_eq_derive :
    ∀ i, i < R → rk i = Hash.deriveRoundKey (Hash.RC.getD (i % 13) 0) i 0 := by
  decide +kernel

/-- The 29 round keys are distinct, with their rotations. -/
theorem keys_distinct :
    ∀ i, i < R → ∀ j, j < R → i ≠ j → (rk i, shift i) ≠ (rk j, shift j) := by
  decide +kernel

/-! ## The round, as an implementation computes it -/

/-- The cross-mix at 521 bits, with the repaired XOR. -/
def crossMixBits (s : St P521) : St P521 :=
  let a' := s.a + s.c * 196883 + (bsFold s.b s.d).1
  let b' := xorR521 ((s.d.val * 744) % P521) s.b
  let c' := s.c + a' * 143 + (bsFold s.b s.d).2
  let d' := xorR521 ((b'.val * 168) % P521) s.d
  ⟨a', b', c', d'⟩

/-- The rotation of round `i`: `a` left by `shift i` bits, `d` left by `521 − shift i`. -/
def rotBits (i : Nat) (s : St P521) : St P521 :=
  ⟨Fin.ofNat P521 (rotl 521 s.a.val (shift i)), s.b, s.c,
   Fin.ofNat P521 (rotl 521 s.d.val (521 - shift i))⟩

/-- Round `i`: the SL(2) step, four Feistel rounds, the cross-mix, the rotation. -/
def roundBits (i : Nat) (s : St P521) : St P521 :=
  rotBits i (crossMixBits (feistel4 (sl2Step (key i).M s)))

theorem val_lt521 (x : Fin P521) : x.val < 2 ^ 521 := by
  have h : x.val < P521 := x.isLt
  have h2 : P521 < 2 ^ 521 := by decide
  omega

theorem rotBits_eq (i : Nat) (s : St P521) : rotBits i s = Round.rotStep (key i) s := by
  have h := shift_le i
  apply St.ext' <;> simp only [rotBits, Round.rotStep, key, key521]
  · rw [rotl521_mul _ _ (val_lt521 _) (by omega), ofNat_val]
  · rw [rotl521_mul _ _ (val_lt521 _) (by omega), ofNat_val]

/-- The line-by-line round is the general round at `key i`. -/
theorem roundBits_eq (i : Nat) (s : St P521) : roundBits i s = round (key i) s := by
  unfold roundBits round
  rw [rotBits_eq]
  rfl

/-! ## The permutation -/

/-- Rounds `0, …, n − 1`. -/
def upTo : Nat → St P521 → St P521
  | 0, s => s
  | n + 1, s => roundBits n (upTo n s)

/-- **The MonsterHash-521 permutation**: `R` rounds. -/
def perm (s : St P521) : St P521 := upTo R s

theorem upTo_injective : ∀ (n : Nat) {s t : St P521}, upTo n s = upTo n t → s = t
  | 0, _, _, h => h
  | n + 1, _, _, h => by
    simp only [upTo, roundBits_eq] at h
    exact upTo_injective n (round_injective (key_valid n) h)

theorem upTo_surjective : ∀ (n : Nat) (t : St P521), ∃ s, upTo n s = t
  | 0, t => ⟨t, rfl⟩
  | n + 1, t => by
    obtain ⟨u, hu⟩ := round_surjective (key_valid n) t
    obtain ⟨s, hs⟩ := upTo_surjective n u
    exact ⟨s, by simp only [upTo, roundBits_eq, hs, hu]⟩

/-- **The permutation is a bijection** of (𝔽ₚ)⁴: injective… -/
theorem perm_injective {s t : St P521} (h : perm s = perm t) : s = t := upTo_injective R h

/-- …and surjective. -/
theorem perm_surjective (t : St P521) : ∃ s, perm s = t := upTo_surjective R t

/-! ## Bytes and field elements -/

/-- Sixty-five bytes as a field element.  They are below `2^520 < p`, so nothing is reduced. -/
def elemOf (g : List Nat) : Fin P521 := Fin.ofNat P521 (leNum g)

theorem elemOf_val (g : List Nat) (hg : ∀ b ∈ g, b < 256) (hl : g.length = 65) :
    (elemOf g).val = leNum g := by
  unfold elemOf
  rw [Fin.val_ofNat]
  apply Nat.mod_eq_of_lt
  have := leNum_lt g hg
  rw [hl] at this
  have h2 : (256 : Nat) ^ 65 < P521 := by decide
  omega

/-! ## Padding and encoding -/

/-- **Padding**: one `0x01` byte, then zero bytes up to a multiple of 130. -/
def pad (m : List Nat) : List Nat :=
  m ++ 1 :: List.replicate ((130 - (m.length + 1) % 130) % 130) 0

theorem pad_length (m : List Nat) : (pad m).length % 130 = 0 := by
  simp only [pad, List.length_append, List.length_cons, List.length_replicate]
  omega

theorem pad_ne_nil (m : List Nat) : pad m ≠ [] := by simp [pad]

theorem pad_bytes (m : List Nat) (hm : ∀ b ∈ m, b < 256) : ∀ b ∈ pad m, b < 256 := by
  intro b hb
  simp only [pad, List.mem_append, List.mem_cons, List.mem_replicate] at hb
  rcases hb with hb | hb | ⟨_, hb⟩
  · exact hm b hb
  · omega
  · omega

theorem unpad_pad (m : List Nat) : unpad (pad m) = m := by
  simp only [unpad, pad, List.reverse_append, List.reverse_cons, List.reverse_replicate,
    List.append_assoc, List.singleton_append, dropWhile_zeros]
  simp

/-- A 130-byte block as two field elements, 65 bytes each. -/
def blockOf (g : List Nat) : Fin P521 × Fin P521 := (elemOf (g.take 65), elemOf (g.drop 65))

/-- Cut a byte string into 130-byte blocks (`f` bounds the recursion). -/
def blocks : Nat → List Nat → List (Fin P521 × Fin P521)
  | 0, _ => []
  | _ + 1, [] => []
  | f + 1, b :: t => blockOf ((b :: t).take 130) :: blocks f ((b :: t).drop 130)

/-- **The encoding** of a message: its padded bytes as a list of blocks. -/
def encode (m : List Nat) : List (Fin P521 × Fin P521) := blocks (pad m).length (pad m)

/-- Blocks back to bytes. -/
def unblock (bs : List (Fin P521 × Fin P521)) : List Nat :=
  (bs.map (fun x => leBytes 65 x.1.val ++ leBytes 65 x.2.val)).flatten

/-- The decoding: blocks back to bytes, then the padding removed. -/
def decode (bs : List (Fin P521 × Fin P521)) : List Nat := unpad (unblock bs)

theorem blocks_nil (f : Nat) : blocks f [] = [] := by cases f <;> rfl

theorem unblock_blockOf (g : List Nat) (hg : ∀ b ∈ g, b < 256) (hl : g.length = 130) :
    leBytes 65 (blockOf g).1.val ++ leBytes 65 (blockOf g).2.val = g := by
  have h1 : (g.take 65).length = 65 := by simp [hl]
  have h2 : (g.drop 65).length = 65 := by simp [hl]
  have b1 : ∀ b ∈ g.take 65, b < 256 := fun b hb => hg b (List.mem_of_mem_take hb)
  have b2 : ∀ b ∈ g.drop 65, b < 256 := fun b hb => hg b (List.mem_of_mem_drop hb)
  have e1 := leBytes_leNum _ b1
  have e2 := leBytes_leNum _ b2
  rw [h1] at e1
  rw [h2] at e2
  simp only [blockOf]
  rw [elemOf_val _ b1 h1, elemOf_val _ b2 h2, e1, e2, List.take_append_drop]

theorem unblock_blocks : ∀ (f : Nat) (l : List Nat), l.length ≤ f → l.length % 130 = 0 →
    (∀ b ∈ l, b < 256) → unblock (blocks f l) = l
  | 0, l, hf, _, _ => by
    have : l = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    rfl
  | _ + 1, [], _, _, _ => rfl
  | f + 1, b :: t, hf, h130, hb => by
    have hlen : 130 ≤ (b :: t).length := by
      have : 0 < (b :: t).length := by simp
      omega
    have ih := unblock_blocks f ((b :: t).drop 130) (by simp only [List.length_drop]; omega)
      (by simp only [List.length_drop]; omega) (fun c hc => hb c (List.mem_of_mem_drop hc))
    simp only [unblock] at ih
    simp only [blocks, unblock, List.map_cons, List.flatten_cons]
    rw [ih, unblock_blockOf _ (fun c hc => hb c (List.mem_of_mem_take hc))
      (by simp only [List.length_take]; omega), List.take_append_drop]

/-- **The encoding is injective**: decoding recovers every byte string. -/
theorem decode_encode (m : List Nat) (hm : ∀ b ∈ m, b < 256) : decode (encode m) = m := by
  unfold decode encode
  rw [unblock_blocks _ _ (Nat.le_refl _) (pad_length m) (pad_bytes m hm), unpad_pad]

theorem encode_injective {m m' : List Nat} (hm : ∀ b ∈ m, b < 256) (hm' : ∀ b ∈ m', b < 256)
    (h : encode m = encode m') : m = m' := by
  rw [← decode_encode m hm, ← decode_encode m' hm', h]

/-- Every message, the empty one included, gives at least one block. -/
theorem encode_ne_nil (m : List Nat) : encode m ≠ [] := by
  unfold encode
  cases h : pad m with
  | nil => exact absurd h (pad_ne_nil m)
  | cons b t => simp [blocks]

theorem blocks_getLast? : ∀ (f : Nat) (l : List Nat), l.length ≤ f → l.length % 130 = 0 →
    l ≠ [] → (blocks f l).getLast? = some (blockOf (l.drop (l.length - 130)))
  | 0, l, hf, _, hne => absurd (List.eq_nil_of_length_eq_zero (by omega)) hne
  | _ + 1, [], _, _, hne => absurd rfl hne
  | f + 1, b :: t, hf, h130, _ => by
    have hlen : 130 ≤ (b :: t).length := by
      have : 0 < (b :: t).length := by simp
      omega
    simp only [blocks]
    by_cases hd : (b :: t).drop 130 = []
    · have hl130 : (b :: t).length = 130 := by
        have := congrArg List.length hd
        simp only [List.length_drop, List.length_nil] at this
        omega
      rw [hd, blocks_nil, hl130, Nat.sub_self, List.drop_zero,
        List.take_of_length_le (by omega)]
      rfl
    · have hgt : 130 < (b :: t).length := by
        have h := hd
        rw [List.drop_eq_nil_iff] at h
        omega
      have ih := blocks_getLast? f ((b :: t).drop 130) (by simp only [List.length_drop]; omega)
        (by simp only [List.length_drop]; omega) hd
      cases hr : blocks f ((b :: t).drop 130) with
      | nil => rw [hr] at ih; simp at ih
      | cons y ys =>
        rw [List.getLast?_cons_cons, ← hr, ih, List.drop_drop]
        congr 3
        simp only [List.length_drop]
        omega

/-- The last 130 padded bytes, which form the last block, contain the `0x01` byte. -/
theorem one_mem_last (m : List Nat) : 1 ∈ (pad m).drop ((pad m).length - 130) := by
  have hz : (130 - (m.length + 1) % 130) % 130 ≤ 129 := by omega
  simp only [pad, List.length_append, List.length_cons, List.length_replicate]
  rw [List.drop_append_of_le_length (by omega)]
  simp

theorem blockOf_ne_zero (g : List Nat) (hg : ∀ b ∈ g, b < 256) (hl : g.length = 130)
    (h1 : 1 ∈ g) : blockOf g ≠ (0, 0) := by
  intro h
  simp only [blockOf, Prod.mk.injEq] at h
  obtain ⟨z1, z2⟩ := h
  have v1 := elemOf_val (g.take 65) (fun b hb => hg b (List.mem_of_mem_take hb)) (by simp [hl])
  have v2 := elemOf_val (g.drop 65) (fun b hb => hg b (List.mem_of_mem_drop hb)) (by simp [hl])
  rw [z1] at v1
  rw [z2] at v2
  have w1 := leNum_eq_zero (g.take 65) (by rw [← v1]; rfl)
  have w2 := leNum_eq_zero (g.drop 65) (by rw [← v2]; rfl)
  rw [← List.take_append_drop 65 g] at h1
  rcases List.mem_append.1 h1 with h | h
  · exact absurd (w1 1 h) (by decide)
  · exact absurd (w2 1 h) (by decide)

/-- **The last block is never zero**, so absorbing it always changes the state.  With
`decode_encode` this makes the padding sponge-compliant. -/
theorem encode_last_ne_zero (m : List Nat) (hm : ∀ b ∈ m, b < 256) :
    ∀ x, (encode m).getLast? = some x → x ≠ (0, 0) := by
  intro x hx
  unfold encode at hx
  rw [blocks_getLast? _ _ (Nat.le_refl _) (pad_length m) (pad_ne_nil m)] at hx
  cases hx
  have hl : 130 ≤ (pad m).length := by
    have h0 := pad_length m
    have h1 : 0 < (pad m).length := by
      simp only [pad, List.length_append, List.length_cons]
      omega
    omega
  apply blockOf_ne_zero
  · intro b hb
    exact pad_bytes m hm b (List.mem_of_mem_drop hb)
  · simp only [List.length_drop]
    omega
  · exact one_mem_last m

/-! ## The sponge -/

/-- The domain tag: the 15 ASCII bytes of `MonsterHash-521`. -/
def TAG : List Nat :=
  [0x4d, 0x6f, 0x6e, 0x73, 0x74, 0x65, 0x72, 0x48, 0x61, 0x73, 0x68, 0x2d, 0x35, 0x32, 0x31]

theorem TAG_eq : TAG = "MonsterHash-521".toList.map Char.toNat := by decide

/-- The initial state for an `L`-byte digest: the rate is zero; the capacity holds the tag and
`L`. -/
def IV (L : Nat) : St P521 := ⟨0, 0, elemOf TAG, Fin.ofNat P521 L⟩

/-- **The two digest lengths start from different states**: so do all lengths below p. -/
theorem IV_inj {L L' : Nat} (hL : L < P521) (hL' : L' < P521) (h : IV L = IV L') : L = L' := by
  have h4 := congrArg Round.St.d h
  simp only [IV] at h4
  have := congrArg Fin.val h4
  rwa [val_ofNat_lt hL, val_ofNat_lt hL'] at this

/-- Absorb one block: add it into the rate, then apply the permutation. -/
def absorb (s : St P521) (x : Fin P521 × Fin P521) : St P521 :=
  perm ⟨s.a + x.1, s.b + x.2, s.c, s.d⟩

/-- **MonsterHash-521 with an `L`-byte digest** (`L` = 64 or 32): the low `L/2` bytes of each
rate word after the last permutation call, little-endian, `a` first. -/
def hashL (L : Nat) (m : List Nat) : List Nat :=
  let s := (encode m).foldl absorb (IV L)
  leBytes (L / 2) s.a.val ++ leBytes (L / 2) s.b.val

/-- **MonsterHash-521**: the 64-byte digest. -/
def hash (m : List Nat) : List Nat := hashL 64 m

/-- The 32-byte option. -/
def hash32 (m : List Nat) : List Nat := hashL 32 m

/-! ## Every round of the permutation: Theorem K -/

/-- **No round of MonsterHash-521 maps a hyperplane onto a hyperplane.** -/
theorem round_no_hyperplane (i : Nat) {η lam : St P521} {e κ : Fin P521} (hη : NZ η)
    (hlam : NZ lam) (h : ∀ x, dot lam (round (key i) x) = κ → dot η x = e) : False :=
  m521_round_no_hyperplane (rk i) (shift i) (by have := shift_le i; omega) hη hlam h

/-- **No round of MonsterHash-521 maps a plane onto a plane.** -/
theorem round_no_plane (i : Nat) {w₀ w₁ w₂ : St P521} (hw : Indep w₁ w₂) {η₁ η₂ : St P521}
    (hη : Indep η₁ η₂) {e₁ e₂ : Fin P521}
    (h : ∀ x, (∃ s t, round (key i) x = pl w₀ w₁ w₂ s t) → dot η₁ x = e₁ ∧ dot η₂ x = e₂) :
    False :=
  m521_round_no_plane (rk i) (shift i) (by have := shift_le i; omega) hw hη h

/-- **No round of MonsterHash-521 maps a line onto a line.** -/
theorem round_no_line (i : Nat) {x₀ u w₀ w₁ : St P521} (hu : NZ u)
    (h : ∀ t, ∃ s, round (key i) (ln x₀ u t) = ln w₀ w₁ s) : False :=
  m521_round_no_line (rk i) (shift i) (by have := shift_le i; omega) hu h

/-! ## Every trail through the whole permutation -/

/-- `S` follows a trail through the whole permutation, as in `V10.PermTrail`. -/
def PermTrail (Δ : St P521) (τ : Nat → Trail P521) (e : Nat → Fin P521 × Fin P521)
    (S : St P521) : Prop :=
  ∀ i, i < R →
    sl2Step (key i).M (upTo i (add S Δ)) = add (sl2Step (key i).M (upTo i S)) (τ i).Δ ∧
    FollowsXM (τ i) (e i) (sl2Step (key i).M (upTo i S))

/-- **Every trail through the whole permutation has at most 1536 right pairs** among the
p⁴ ≈ 2²⁰⁸⁴ inputs, for every nonzero input difference: its first two rounds already allow no
more (Theorems E and G). -/
theorem perm_trail_bound (Δ : St P521) (hΔ : Δ ≠ ⟨0, 0, 0, 0⟩) (τ : Nat → Trail P521)
    (e : Nat → Fin P521 × Fin P521) : AtMost (PermTrail Δ τ e) 1536 := by
  refine (two_round_bound (key 0) (key 1) (key_valid 0) (key_valid 1).toLin Δ hΔ (τ 0) (τ 1)
    (e 0) (e 1)).mono ?_
  intro S h
  obtain ⟨a0, f0⟩ := h 0 (by decide)
  obtain ⟨a1, f1⟩ := h 1 (by decide)
  simp only [upTo, roundBits_eq] at a0 f0 a1 f1
  exact ⟨a0, f0, a1, f1⟩

end MonsterHash.V521
