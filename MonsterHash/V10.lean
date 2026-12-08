/-
MonsterHash v1.0, draft of 3 December 2026: a true sponge over p = 2^127 − 1.

The state is four field elements (a, b, c, d).  The rate is (a, b) and the capacity is
(c, d): the message is added into a and b only.  Every block goes through the same
permutation `perm`: sixteen rounds of v0.8's round, carried to 127-bit words, under sixteen
fixed round keys.  `reference/monsterhash_v10.py` is the reference implementation; its test
vectors are checked in `KAT10.lean`.

* `key_valid`: every round key is valid, so every theorem of `Instances.lean` holds for
  every round of the permutation.
* `rk_eq_derive`: the round keys are v0.8's `derive_round_key` with the message block 0.
* `roundBits_eq`: round `i` computed with bit rotations, as an implementation computes it,
  is the general round at `key i`.
* `perm_injective`, `perm_surjective`: the permutation is a bijection.
* `decode_encode`: padding and encoding are injective on byte strings.  `encode_ne_nil`,
  `encode_last_ne_zero`: there is always a block, and the last one is never zero.  Together
  these make the padding sponge-compliant.
* `perm_trail_bound`: every differential trail through the whole permutation has at most
  1536 right pairs among the p⁴ ≈ 2⁵⁰⁸ inputs.
-/
import MonsterHash.Instances

namespace MonsterHash.V10
open MonsterHash MonsterHash.Fold MonsterHash.Shortcut MonsterHash.RightPairs
  MonsterHash.CrossMix MonsterHash.TheoremG MonsterHash.Instances
open MonsterHash.Round (St St.ext' Key sl2Step feistel4 round round_injective round_surjective)

/-! ## Round keys -/

/-- Rounds per permutation call, set by the round-count experiments (`experiments/round_count`). -/
def R : Nat := 16

/-- Round key `i`: v0.8's round constant number `i mod 13`, XORed with `i` times the 64-bit
golden ratio. -/
def rk (i : Nat) : Nat := (Hash.RC.getD (i % 13) 0 ^^^ (i * Hash.GOLDEN)) &&& Hash.M64

/-- The rotation amount of round `i`, in `[5, 122]`. -/
def shift (i : Nat) : Nat := (rk i >>> 18) % 118 + 5

theorem shift_le (i : Nat) : shift i ≤ 122 := by
  unfold shift
  have := Nat.mod_lt (rk i >>> 18) (show 118 > 0 by decide)
  omega

/-- The key of round `i`: v0.8's SL(2) matrix for `rk i`, rotation by `shift i` bits, and the
repaired XOR at 127 bits with v0.8's masks. -/
def key (i : Nat) : Key P127 := key127 (rk i) (shift i)

/-- **Every round key is valid.** -/
theorem key_valid (i : Nat) : (key i).Valid :=
  key127_valid _ _ (by have := shift_le i; omega)

/-- The round keys are v0.8's `derive_round_key` with the message block set to 0. -/
theorem rk_eq_derive :
    ∀ i, i < R → rk i = Hash.deriveRoundKey (Hash.RC.getD (i % 13) 0) i 0 := by
  decide +kernel

/-! ## The round, as an implementation computes it -/

/-- The cross-mix at 127 bits, with the repaired XOR. -/
def crossMixBits (s : St P127) : St P127 :=
  let a' := s.a + s.c * 196883 + (bsFold s.b s.d).1
  let b' := xorR127 ((s.d.val * 744) % P127) s.b
  let c' := s.c + a' * 143 + (bsFold s.b s.d).2
  let d' := xorR127 ((b'.val * 168) % P127) s.d
  ⟨a', b', c', d'⟩

/-- The rotation of round `i`: `a` left by `shift i` bits, `d` left by `127 − shift i`. -/
def rotBits (i : Nat) (s : St P127) : St P127 :=
  ⟨Fin.ofNat P127 (rotl 127 s.a.val (shift i)), s.b, s.c,
   Fin.ofNat P127 (rotl 127 s.d.val (127 - shift i))⟩

/-- Round `i`: the SL(2) step, four Feistel rounds, the cross-mix, the rotation. -/
def roundBits (i : Nat) (s : St P127) : St P127 :=
  rotBits i (crossMixBits (feistel4 (sl2Step (key i).M s)))

/-- A 127-bit rotation by `s` is multiplication by `2^s` modulo `2^127 − 1`. -/
theorem rotl127_mul (x s : Nat) (hx : x < 2 ^ 127) (hs : s ≤ 127) :
    Fin.ofNat P127 (rotl 127 x s) = Fin.ofNat P127 x * Fin.ofNat P127 (2 ^ s) := by
  rw [rotl_eq 127 x s hx hs]
  have hTS : Fin.ofNat P127 (2 ^ (127 - s)) * Fin.ofNat P127 (2 ^ s) = 1 := by
    rw [← ofNat_mul, ← Nat.pow_add, show 127 - s + s = 127 by omega]
    decide +kernel
  have hx' : Fin.ofNat P127 x =
      Fin.ofNat P127 (x / 2 ^ (127 - s)) * Fin.ofNat P127 (2 ^ (127 - s)) +
        Fin.ofNat P127 (x % 2 ^ (127 - s)) := by
    rw [← ofNat_mul, ← ofNat_add, Nat.div_add_mod']
  rw [ofNat_add, ofNat_mul, hx']
  grind

theorem val_lt127 (x : Fin P127) : x.val < 2 ^ 127 := by
  have h : x.val < P127 := x.isLt
  have h2 : P127 < 2 ^ 127 := by decide
  omega

theorem rotBits_eq (i : Nat) (s : St P127) : rotBits i s = Round.rotStep (key i) s := by
  have h := shift_le i
  apply St.ext' <;> simp only [rotBits, Round.rotStep, key, key127]
  · rw [rotl127_mul _ _ (val_lt127 _) (by omega), ofNat_val]
  · rw [rotl127_mul _ _ (val_lt127 _) (by omega), ofNat_val]

/-- The line-by-line round is the general round at `key i`. -/
theorem roundBits_eq (i : Nat) (s : St P127) : roundBits i s = round (key i) s := by
  unfold roundBits round
  rw [rotBits_eq]
  rfl

/-! ## The permutation -/

/-- Rounds `0, …, n − 1`. -/
def upTo : Nat → St P127 → St P127
  | 0, s => s
  | n + 1, s => roundBits n (upTo n s)

/-- **The v1.0 permutation**: `R` rounds. -/
def perm (s : St P127) : St P127 := upTo R s

theorem upTo_injective : ∀ (n : Nat) {s t : St P127}, upTo n s = upTo n t → s = t
  | 0, _, _, h => h
  | n + 1, _, _, h => by
    simp only [upTo, roundBits_eq] at h
    exact upTo_injective n (round_injective (key_valid n) h)

theorem upTo_surjective : ∀ (n : Nat) (t : St P127), ∃ s, upTo n s = t
  | 0, t => ⟨t, rfl⟩
  | n + 1, t => by
    obtain ⟨u, hu⟩ := round_surjective (key_valid n) t
    obtain ⟨s, hs⟩ := upTo_surjective n u
    exact ⟨s, by simp only [upTo, roundBits_eq, hs, hu]⟩

/-- **The permutation is a bijection** of (𝔽ₚ)⁴: injective… -/
theorem perm_injective {s t : St P127} (h : perm s = perm t) : s = t := upTo_injective R h

/-- …and surjective. -/
theorem perm_surjective (t : St P127) : ∃ s, perm s = t := upTo_surjective R t

/-! ## Bytes and field elements -/

/-- Little-endian bytes to a number. -/
def leNum : List Nat → Nat
  | [] => 0
  | b :: t => b + 256 * leNum t

/-- A number to `n` little-endian bytes. -/
def leBytes : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, x => x % 256 :: leBytes n (x / 256)

theorem leBytes_leNum : ∀ (l : List Nat), (∀ b ∈ l, b < 256) → leBytes l.length (leNum l) = l
  | [], _ => rfl
  | b :: t, h => by
    have hb : b < 256 := h b (by simp)
    have ht := leBytes_leNum t (fun c hc => h c (by simp [hc]))
    simp only [List.length_cons, leBytes, leNum]
    have e1 : (b + 256 * leNum t) % 256 = b := by omega
    have e2 : (b + 256 * leNum t) / 256 = leNum t := by omega
    rw [e1, e2, ht]

theorem leNum_lt : ∀ (l : List Nat), (∀ b ∈ l, b < 256) → leNum l < 256 ^ l.length
  | [], _ => by simp [leNum]
  | b :: t, h => by
    have hb : b < 256 := h b (by simp)
    have ht := leNum_lt t (fun c hc => h c (by simp [hc]))
    simp only [leNum, List.length_cons, Nat.pow_succ]
    have : 256 * (leNum t + 1) ≤ 256 * 256 ^ t.length := Nat.mul_le_mul_left 256 ht
    rw [Nat.mul_comm 256 (256 ^ t.length)] at this
    omega

theorem leNum_eq_zero : ∀ (l : List Nat), leNum l = 0 → ∀ b ∈ l, b = 0
  | [], _ => by simp
  | b :: t, h => by
    simp only [leNum] at h
    have hb : b = 0 := by omega
    have ht : leNum t = 0 := by omega
    intro c hc
    rcases List.mem_cons.1 hc with hc | hc
    · rw [hc, hb]
    · exact leNum_eq_zero t ht c hc

/-- Fifteen bytes as a field element.  They are below `2^120 < p`, so nothing is reduced. -/
def elemOf (g : List Nat) : Fin P127 := Fin.ofNat P127 (leNum g)

theorem elemOf_val (g : List Nat) (hg : ∀ b ∈ g, b < 256) (hl : g.length = 15) :
    (elemOf g).val = leNum g := by
  unfold elemOf
  rw [Fin.val_ofNat]
  apply Nat.mod_eq_of_lt
  have := leNum_lt g hg
  rw [hl] at this
  have h2 : (256 : Nat) ^ 15 < P127 := by decide
  omega

/-! ## Padding and encoding -/

/-- **Padding**: one `0x01` byte, then zero bytes up to a multiple of 30. -/
def pad (m : List Nat) : List Nat := m ++ 1 :: List.replicate ((30 - (m.length + 1) % 30) % 30) 0

theorem pad_length (m : List Nat) : (pad m).length % 30 = 0 := by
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

/-- Undo the padding: drop the trailing zero bytes, then the `0x01`. -/
def unpad (l : List Nat) : List Nat := ((l.reverse.dropWhile (· == 0)).drop 1).reverse

theorem dropWhile_zeros (z : Nat) (t : List Nat) :
    (List.replicate z 0 ++ 1 :: t).dropWhile (· == 0) = 1 :: t := by
  induction z with
  | zero => simp
  | succ z ih => simp [List.replicate_succ, ih]

theorem unpad_pad (m : List Nat) : unpad (pad m) = m := by
  simp only [unpad, pad, List.reverse_append, List.reverse_cons, List.reverse_replicate,
    List.append_assoc, List.singleton_append, dropWhile_zeros]
  simp

/-- A 30-byte block as two field elements, 15 bytes each. -/
def blockOf (g : List Nat) : Fin P127 × Fin P127 := (elemOf (g.take 15), elemOf (g.drop 15))

/-- Cut a byte string into 30-byte blocks (`f` bounds the recursion). -/
def blocks : Nat → List Nat → List (Fin P127 × Fin P127)
  | 0, _ => []
  | _ + 1, [] => []
  | f + 1, b :: t => blockOf ((b :: t).take 30) :: blocks f ((b :: t).drop 30)

/-- **The encoding** of a message: its padded bytes as a list of blocks. -/
def encode (m : List Nat) : List (Fin P127 × Fin P127) := blocks (pad m).length (pad m)

/-- Blocks back to bytes. -/
def unblock (bs : List (Fin P127 × Fin P127)) : List Nat :=
  (bs.map (fun x => leBytes 15 x.1.val ++ leBytes 15 x.2.val)).flatten

/-- The decoding: blocks back to bytes, then the padding removed. -/
def decode (bs : List (Fin P127 × Fin P127)) : List Nat := unpad (unblock bs)

theorem blocks_nil (f : Nat) : blocks f [] = [] := by cases f <;> rfl

theorem unblock_blockOf (g : List Nat) (hg : ∀ b ∈ g, b < 256) (hl : g.length = 30) :
    leBytes 15 (blockOf g).1.val ++ leBytes 15 (blockOf g).2.val = g := by
  have h1 : (g.take 15).length = 15 := by simp [hl]
  have h2 : (g.drop 15).length = 15 := by simp [hl]
  have b1 : ∀ b ∈ g.take 15, b < 256 := fun b hb => hg b (List.mem_of_mem_take hb)
  have b2 : ∀ b ∈ g.drop 15, b < 256 := fun b hb => hg b (List.mem_of_mem_drop hb)
  have e1 := leBytes_leNum _ b1
  have e2 := leBytes_leNum _ b2
  rw [h1] at e1
  rw [h2] at e2
  simp only [blockOf]
  rw [elemOf_val _ b1 h1, elemOf_val _ b2 h2, e1, e2, List.take_append_drop]

theorem unblock_blocks : ∀ (f : Nat) (l : List Nat), l.length ≤ f → l.length % 30 = 0 →
    (∀ b ∈ l, b < 256) → unblock (blocks f l) = l
  | 0, l, hf, _, _ => by
    have : l = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    rfl
  | _ + 1, [], _, _, _ => rfl
  | f + 1, b :: t, hf, h30, hb => by
    have hlen : 30 ≤ (b :: t).length := by
      have : 0 < (b :: t).length := by simp
      omega
    have ih := unblock_blocks f ((b :: t).drop 30) (by simp only [List.length_drop]; omega)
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

theorem blocks_getLast? : ∀ (f : Nat) (l : List Nat), l.length ≤ f → l.length % 30 = 0 →
    l ≠ [] → (blocks f l).getLast? = some (blockOf (l.drop (l.length - 30)))
  | 0, l, hf, _, hne => absurd (List.eq_nil_of_length_eq_zero (by omega)) hne
  | _ + 1, [], _, _, hne => absurd rfl hne
  | f + 1, b :: t, hf, h30, _ => by
    have hlen : 30 ≤ (b :: t).length := by
      have : 0 < (b :: t).length := by simp
      omega
    simp only [blocks]
    by_cases hd : (b :: t).drop 30 = []
    · have hl30 : (b :: t).length = 30 := by
        have := congrArg List.length hd
        simp only [List.length_drop, List.length_nil] at this
        omega
      rw [hd, blocks_nil, hl30, Nat.sub_self, List.drop_zero,
        List.take_of_length_le (by omega)]
      rfl
    · have hgt : 30 < (b :: t).length := by
        have h := hd
        rw [List.drop_eq_nil_iff] at h
        omega
      have ih := blocks_getLast? f ((b :: t).drop 30) (by simp only [List.length_drop]; omega)
        (by simp only [List.length_drop]; omega) hd
      cases hr : blocks f ((b :: t).drop 30) with
      | nil => rw [hr] at ih; simp at ih
      | cons y ys =>
        rw [List.getLast?_cons_cons, ← hr, ih, List.drop_drop]
        congr 3
        simp only [List.length_drop]
        omega

/-- The last 30 padded bytes, which form the last block, contain the `0x01` byte. -/
theorem one_mem_last (m : List Nat) : 1 ∈ (pad m).drop ((pad m).length - 30) := by
  have hz : (30 - (m.length + 1) % 30) % 30 ≤ 29 := by omega
  simp only [pad, List.length_append, List.length_cons, List.length_replicate]
  rw [List.drop_append_of_le_length (by omega)]
  simp

theorem blockOf_ne_zero (g : List Nat) (hg : ∀ b ∈ g, b < 256) (hl : g.length = 30)
    (h1 : 1 ∈ g) : blockOf g ≠ (0, 0) := by
  intro h
  simp only [blockOf, Prod.mk.injEq] at h
  obtain ⟨z1, z2⟩ := h
  have v1 := elemOf_val (g.take 15) (fun b hb => hg b (List.mem_of_mem_take hb)) (by simp [hl])
  have v2 := elemOf_val (g.drop 15) (fun b hb => hg b (List.mem_of_mem_drop hb)) (by simp [hl])
  rw [z1] at v1
  rw [z2] at v2
  have w1 := leNum_eq_zero (g.take 15) (by rw [← v1]; rfl)
  have w2 := leNum_eq_zero (g.drop 15) (by rw [← v2]; rfl)
  rw [← List.take_append_drop 15 g] at h1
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
  have hl : 30 ≤ (pad m).length := by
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

/-- The domain tag: the 15 ASCII bytes of `MonsterHash-1.0`. -/
def TAG : List Nat :=
  [0x4d, 0x6f, 0x6e, 0x73, 0x74, 0x65, 0x72, 0x48, 0x61, 0x73, 0x68, 0x2d, 0x31, 0x2e, 0x30]

theorem TAG_eq : TAG = "MonsterHash-1.0".toList.map Char.toNat := by decide

/-- The initial state: the rate is zero; the capacity holds the tag and the digest length
in bytes. -/
def IV : St P127 := ⟨0, 0, elemOf TAG, 32⟩

/-- Absorb one block: add it into the rate, then apply the permutation. -/
def absorb (s : St P127) (x : Fin P127 × Fin P127) : St P127 :=
  perm ⟨s.a + x.1, s.b + x.2, s.c, s.d⟩

/-- **MonsterHash v1.0**: the 32-byte digest of a byte string, the rate words after the last
permutation call, 16 little-endian bytes each. -/
def hash (m : List Nat) : List Nat :=
  let s := (encode m).foldl absorb IV
  leBytes 16 s.a.val ++ leBytes 16 s.b.val

/-! ## Every trail through the whole permutation -/

/-- `S` follows a trail through the whole permutation: in every round `i`, the pair
`(S, S + Δ)` enters round `i`'s Feistel step with difference `(τ i).Δ`, follows `τ i` there
and shows `e i` at that round's cross-mix fold.  The XORs are not constrained: a trail that
also fixes them has fewer pairs. -/
def PermTrail (Δ : St P127) (τ : Nat → Trail P127) (e : Nat → Fin P127 × Fin P127)
    (S : St P127) : Prop :=
  ∀ i, i < R →
    sl2Step (key i).M (upTo i (add S Δ)) = add (sl2Step (key i).M (upTo i S)) (τ i).Δ ∧
    FollowsXM (τ i) (e i) (sl2Step (key i).M (upTo i S))

/-- **Every trail through the whole permutation has at most 1536 right pairs** among the
p⁴ ≈ 2⁵⁰⁸ inputs, for every nonzero input difference: its first two rounds already allow no
more (Theorems E and G).  An attacker who controls only the rate has p² inputs to try, so
the bound holds there too. -/
theorem perm_trail_bound (Δ : St P127) (hΔ : Δ ≠ ⟨0, 0, 0, 0⟩) (τ : Nat → Trail P127)
    (e : Nat → Fin P127 × Fin P127) : AtMost (PermTrail Δ τ e) 1536 := by
  refine (two_round_bound (key 0) (key 1) (key_valid 0) (key_valid 1).toLin Δ hΔ (τ 0) (τ 1)
    (e 0) (e 1)).mono ?_
  intro S h
  obtain ⟨a0, f0⟩ := h 0 (by decide)
  obtain ⟨a1, f1⟩ := h 1 (by decide)
  simp only [upTo, roundBits_eq] at a0 f0 a1 f1
  exact ⟨a0, f0, a1, f1⟩

end MonsterHash.V10
