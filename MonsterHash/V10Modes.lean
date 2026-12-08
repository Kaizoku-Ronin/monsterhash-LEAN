/-
MonsterHash v1.0 modes (proposal of 4 December 2026, `SPEC-v1.0-modes.md`): an extendable-output
function, a MAC, a KDF and a keystream, each the v1.0 sponge on `V10.perm` with its own initial
value `(0, 0, TAG, L)`, and the MonsterAEAD-1.0 recipe built from them.  The reference is
`reference/monsterhash_modes.py`; `KATModes.lean` checks its vectors.

Proved here:
* **V6** (`iv_inj`, `tags_distinct`): the five tags are distinct words below 2¹²⁰, so calls with
  different modes or different output lengths start from different states.
* **V7** (`xofIn_inj`, `macIn_inj`, `kdfIn_inj`, `streamIn_inj`, and `*_encode_inj`): each mode's
  absorbed string determines its inputs, so with `encode_injective` different inputs give
  different block sequences.
* **V8** (`aead_correct`, `xofU_prefix`): decryption inverts the AEAD recipe, and the unbounded
  XOF's outputs are prefixes of each other.
-/
import MonsterHash.V10

namespace MonsterHash.V10.Modes
open MonsterHash MonsterHash.V10
open MonsterHash.Round (St)

/-! ## Encodings -/

/-- `enc(x)`: the length of `x` as 8 bytes little-endian, then `x`. -/
def enc (x : List Nat) : List Nat := leBytes 8 x.length ++ x

/-- `keyblock(k)`: `enc(k)`, then zero bytes up to whole 30-byte blocks. -/
def keyblock (k : List Nat) : List Nat :=
  enc k ++ List.replicate ((30 - (enc k).length % 30) % 30) 0

theorem leBytes_length : ∀ (k n : Nat), (leBytes k n).length = k
  | 0, _ => rfl
  | k + 1, n => by simp only [leBytes, List.length_cons, leBytes_length k (n / 256)]

theorem leNum_leBytes : ∀ (k n : Nat), n < 256 ^ k → leNum (leBytes k n) = n
  | 0, n, h => by simp only [Nat.pow_zero] at h; simp only [leBytes, leNum]; omega
  | k + 1, n, h => by
    have h' : n / 256 < 256 ^ k := by
      apply Nat.div_lt_of_lt_mul
      rw [Nat.pow_succ, Nat.mul_comm] at h
      exact h
    simp only [leBytes, leNum, leNum_leBytes k (n / 256) h']
    omega

theorem leBytes_inj {k n n' : Nat} (hn : n < 256 ^ k) (hn' : n' < 256 ^ k)
    (h : leBytes k n = leBytes k n') : n = n' := by
  rw [← leNum_leBytes k n hn, ← leNum_leBytes k n' hn', h]

theorem leBytes_lt : ∀ (k n : Nat), ∀ b ∈ leBytes k n, b < 256
  | 0, _ => by simp [leBytes]
  | k + 1, n => by
    intro b hb
    simp only [leBytes, List.mem_cons] at hb
    rcases hb with h | h
    · omega
    · exact leBytes_lt k (n / 256) b h

/-- `enc` followed by anything decodes uniquely. -/
theorem enc_append_inj {x y x' y' : List Nat} (hx : x.length < 2 ^ 64) (hx' : x'.length < 2 ^ 64)
    (h : enc x ++ y = enc x' ++ y') : x = x' ∧ y = y' := by
  unfold enc at h
  rw [List.append_assoc, List.append_assoc] at h
  obtain ⟨h1, h2⟩ := List.append_inj h (by rw [leBytes_length, leBytes_length])
  have hl : x.length = x'.length :=
    leBytes_inj (k := 8) (by have : (2 : Nat) ^ 64 = 256 ^ 8 := by decide
                             omega) (by have : (2 : Nat) ^ 64 = 256 ^ 8 := by decide
                                        omega) h1
  exact List.append_inj h2 hl

/-- `keyblock` followed by anything decodes uniquely. -/
theorem keyblock_append_inj {k y k' y' : List Nat} (hk : k.length < 2 ^ 64)
    (hk' : k'.length < 2 ^ 64) (h : keyblock k ++ y = keyblock k' ++ y') : k = k' ∧ y = y' := by
  unfold keyblock at h
  rw [List.append_assoc, List.append_assoc] at h
  obtain ⟨hkk, h2⟩ := enc_append_inj hk hk' h
  subst hkk
  exact ⟨rfl, List.append_cancel_left h2⟩

/-! ## The modes' tags and initial values -/

def tagXOF : List Nat := [0x4d, 0x6f, 0x6e, 0x73, 0x74, 0x65, 0x72, 0x58, 0x4f, 0x46, 0x2d, 0x31, 0x2e, 0x30]
def tagMAC : List Nat := [0x4d, 0x6f, 0x6e, 0x73, 0x74, 0x65, 0x72, 0x4d, 0x41, 0x43, 0x2d, 0x31, 0x2e, 0x30]
def tagKDF : List Nat := [0x4d, 0x6f, 0x6e, 0x73, 0x74, 0x65, 0x72, 0x4b, 0x44, 0x46, 0x2d, 0x31, 0x2e, 0x30]
def tagSTR : List Nat := [0x4d, 0x6f, 0x6e, 0x73, 0x74, 0x65, 0x72, 0x53, 0x54, 0x52, 0x2d, 0x31, 0x2e, 0x30]

theorem tags_ascii : tagXOF = "MonsterXOF-1.0".toList.map Char.toNat ∧
    tagMAC = "MonsterMAC-1.0".toList.map Char.toNat ∧
    tagKDF = "MonsterKDF-1.0".toList.map Char.toNat ∧
    tagSTR = "MonsterSTR-1.0".toList.map Char.toNat := by decide

/-- The five modes: the hash (V10.hash) and the four new ones. -/
inductive Mode | hash | xof | mac | kdf | stream
  deriving DecidableEq

def Mode.tag : Mode → List Nat
  | .hash => TAG | .xof => tagXOF | .mac => tagMAC | .kdf => tagKDF | .stream => tagSTR

/-- The initial value `(0, 0, TAG, L)`. -/
def iv (m : Mode) (L : Nat) : St P127 := ⟨0, 0, elemOf m.tag, Fin.ofNat P127 L⟩

theorem iv_hash : iv .hash 32 = IV := rfl

/-- The tag words, as numbers. -/
theorem tag_words : (elemOf TAG).val = 0x302e312d68736148726574736e6f4d ∧
    (elemOf tagXOF).val = 0x302e312d464f58726574736e6f4d ∧
    (elemOf tagMAC).val = 0x302e312d43414d726574736e6f4d ∧
    (elemOf tagKDF).val = 0x302e312d46444b726574736e6f4d ∧
    (elemOf tagSTR).val = 0x302e312d525453726574736e6f4d := by decide

/-- **V6a.** The five tags are distinct field elements below 2¹²⁰. -/
theorem tags_distinct (m m' : Mode) (h : elemOf m.tag = elemOf m'.tag) : m = m' := by
  have hv := congrArg Fin.val h
  obtain ⟨t0, t1, t2, t3, t4⟩ := tag_words
  cases m <;> cases m' <;> simp only [Mode.tag, t0, t1, t2, t3, t4] at hv <;> first | rfl | omega

theorem tags_lt (m : Mode) : (elemOf m.tag).val < 2 ^ 120 := by
  obtain ⟨t0, t1, t2, t3, t4⟩ := tag_words
  cases m <;> simp only [Mode.tag, t0, t1, t2, t3, t4] <;> decide

/-- **V6.** Different modes, or different output lengths below p, give different initial
values: domain separation in the capacity. -/
theorem iv_inj {m m' : Mode} {L L' : Nat} (hL : L < P127) (hL' : L' < P127)
    (h : iv m L = iv m' L') : m = m' ∧ L = L' := by
  simp only [iv, St.mk.injEq] at h
  obtain ⟨-, -, hc, hd⟩ := h
  refine ⟨tags_distinct m m' hc, ?_⟩
  have := congrArg Fin.val hd
  rwa [Fin.val_ofNat, Fin.val_ofNat, Nat.mod_eq_of_lt hL, Nat.mod_eq_of_lt hL'] at this

/-! ## Absorbing and squeezing -/

/-- Pad, encode and absorb a byte string from the state `s`. -/
def absorbAll (s : St P127) (m : List Nat) : St P127 := (encode m).foldl absorb s

theorem hash_eq (m : List Nat) :
    hash m = leBytes 16 (absorbAll (iv .hash 32) m).a.val ++
      leBytes 16 (absorbAll (iv .hash 32) m).b.val := rfl

/-- 30 output bytes: the low 15 bytes of `a`, then of `b`. -/
def emit (s : St P127) : List Nat := leBytes 15 s.a.val ++ leBytes 15 s.b.val

/-- `k` output blocks, applying the permutation between them. -/
def squeezeBlocks : Nat → St P127 → List Nat
  | 0, _ => []
  | k + 1, s => emit s ++ squeezeBlocks k (perm s)

/-- The first `n` output bytes. -/
def squeeze (n : Nat) (s : St P127) : List Nat := (squeezeBlocks ((n + 29) / 30) s).take n

/-- What each mode absorbs. -/
def xofIn (S M : List Nat) : List Nat := enc S ++ M
def macIn (K S M : List Nat) : List Nat := keyblock K ++ (enc S ++ M)
def kdfIn (K S salt info : List Nat) : List Nat := keyblock K ++ (enc S ++ (enc salt ++ info))
def streamIn (K S nonce : List Nat) : List Nat := keyblock K ++ (enc S ++ enc nonce)

/-- **MonsterXOF-1.0**, `L` bytes (`L ≥ 1`). -/
def xof (S M : List Nat) (L : Nat) : List Nat := squeeze L (absorbAll (iv .xof L) (xofIn S M))
/-- **MonsterXOF-1.0** unbounded (L = 0): the first `n` bytes. -/
def xofU (S M : List Nat) (n : Nat) : List Nat := squeeze n (absorbAll (iv .xof 0) (xofIn S M))
/-- **MonsterMAC-1.0**, an `L`-byte tag. -/
def mac (K S M : List Nat) (L : Nat) : List Nat := squeeze L (absorbAll (iv .mac L) (macIn K S M))
/-- **MonsterKDF-1.0**, `L` bytes. -/
def kdf (K S salt info : List Nat) (L : Nat) : List Nat :=
  squeeze L (absorbAll (iv .kdf L) (kdfIn K S salt info))
/-- **MonsterSTR-1.0**: the first `n` keystream bytes. -/
def stream (K S nonce : List Nat) (n : Nat) : List Nat :=
  squeeze n (absorbAll (iv .stream 0) (streamIn K S nonce))

/-! ## V7: each mode's input decodes uniquely -/

theorem xofIn_inj {S M S' M' : List Nat} (hS : S.length < 2 ^ 64) (hS' : S'.length < 2 ^ 64)
    (h : xofIn S M = xofIn S' M') : S = S' ∧ M = M' := enc_append_inj hS hS' h

theorem macIn_inj {K S M K' S' M' : List Nat} (hK : K.length < 2 ^ 64) (hK' : K'.length < 2 ^ 64)
    (hS : S.length < 2 ^ 64) (hS' : S'.length < 2 ^ 64) (h : macIn K S M = macIn K' S' M') :
    K = K' ∧ S = S' ∧ M = M' := by
  obtain ⟨h1, h2⟩ := keyblock_append_inj hK hK' h
  obtain ⟨h3, h4⟩ := enc_append_inj hS hS' h2
  exact ⟨h1, h3, h4⟩

theorem kdfIn_inj {K S salt info K' S' salt' info' : List Nat} (hK : K.length < 2 ^ 64)
    (hK' : K'.length < 2 ^ 64) (hS : S.length < 2 ^ 64) (hS' : S'.length < 2 ^ 64)
    (ht : salt.length < 2 ^ 64) (ht' : salt'.length < 2 ^ 64)
    (h : kdfIn K S salt info = kdfIn K' S' salt' info') :
    K = K' ∧ S = S' ∧ salt = salt' ∧ info = info' := by
  obtain ⟨h1, h2⟩ := keyblock_append_inj hK hK' h
  obtain ⟨h3, h4⟩ := enc_append_inj hS hS' h2
  obtain ⟨h5, h6⟩ := enc_append_inj ht ht' h4
  exact ⟨h1, h3, h5, h6⟩

theorem streamIn_inj {K S nonce K' S' nonce' : List Nat} (hK : K.length < 2 ^ 64)
    (hK' : K'.length < 2 ^ 64) (hS : S.length < 2 ^ 64) (hS' : S'.length < 2 ^ 64)
    (hn : nonce.length < 2 ^ 64) (hn' : nonce'.length < 2 ^ 64)
    (h : streamIn K S nonce = streamIn K' S' nonce') : K = K' ∧ S = S' ∧ nonce = nonce' := by
  obtain ⟨h1, h2⟩ := keyblock_append_inj hK hK' h
  obtain ⟨h3, h4⟩ := enc_append_inj hS hS' h2
  have := enc_append_inj (y := []) (y' := []) hn hn' (by rw [h4])
  exact ⟨h1, h3, this.1⟩

/-- Bytes stay bytes. -/
def Bytes (l : List Nat) : Prop := ∀ b ∈ l, b < 256

theorem enc_bytes {x : List Nat} (hx : Bytes x) : Bytes (enc x) := by
  intro b hb
  simp only [enc, List.mem_append] at hb
  rcases hb with h | h
  · exact leBytes_lt 8 _ b h
  · exact hx b h

theorem keyblock_bytes {k : List Nat} (hk : Bytes k) : Bytes (keyblock k) := by
  intro b hb
  simp only [keyblock, List.mem_append, List.mem_replicate] at hb
  rcases hb with h | ⟨-, h⟩
  · exact enc_bytes hk b h
  · omega

theorem append_bytes {x y : List Nat} (hx : Bytes x) (hy : Bytes y) : Bytes (x ++ y) := by
  intro b hb
  rcases List.mem_append.1 hb with h | h
  · exact hx b h
  · exact hy b h

/-- **V7 (XOF).**  Different inputs give different block sequences. -/
theorem xof_encode_inj {S M S' M' : List Nat} (hS : S.length < 2 ^ 64) (hS' : S'.length < 2 ^ 64)
    (bS : Bytes S) (bM : Bytes M) (bS' : Bytes S') (bM' : Bytes M')
    (h : encode (xofIn S M) = encode (xofIn S' M')) : S = S' ∧ M = M' :=
  xofIn_inj hS hS' (encode_injective (append_bytes (enc_bytes bS) bM)
    (append_bytes (enc_bytes bS') bM') h)

/-- **V7 (MAC).** -/
theorem mac_encode_inj {K S M K' S' M' : List Nat} (hK : K.length < 2 ^ 64)
    (hK' : K'.length < 2 ^ 64) (hS : S.length < 2 ^ 64) (hS' : S'.length < 2 ^ 64)
    (bK : Bytes K) (bS : Bytes S) (bM : Bytes M) (bK' : Bytes K') (bS' : Bytes S')
    (bM' : Bytes M') (h : encode (macIn K S M) = encode (macIn K' S' M')) :
    K = K' ∧ S = S' ∧ M = M' :=
  macIn_inj hK hK' hS hS' (encode_injective
    (append_bytes (keyblock_bytes bK) (append_bytes (enc_bytes bS) bM))
    (append_bytes (keyblock_bytes bK') (append_bytes (enc_bytes bS') bM')) h)

/-- **V7 (KDF).** -/
theorem kdf_encode_inj {K S salt info K' S' salt' info' : List Nat} (hK : K.length < 2 ^ 64)
    (hK' : K'.length < 2 ^ 64) (hS : S.length < 2 ^ 64) (hS' : S'.length < 2 ^ 64)
    (ht : salt.length < 2 ^ 64) (ht' : salt'.length < 2 ^ 64)
    (bK : Bytes K) (bS : Bytes S) (bt : Bytes salt) (bi : Bytes info)
    (bK' : Bytes K') (bS' : Bytes S') (bt' : Bytes salt') (bi' : Bytes info')
    (h : encode (kdfIn K S salt info) = encode (kdfIn K' S' salt' info')) :
    K = K' ∧ S = S' ∧ salt = salt' ∧ info = info' :=
  kdfIn_inj hK hK' hS hS' ht ht' (encode_injective
    (append_bytes (keyblock_bytes bK) (append_bytes (enc_bytes bS) (append_bytes (enc_bytes bt) bi)))
    (append_bytes (keyblock_bytes bK') (append_bytes (enc_bytes bS')
      (append_bytes (enc_bytes bt') bi'))) h)

/-- **V7 (stream).** -/
theorem stream_encode_inj {K S nonce K' S' nonce' : List Nat} (hK : K.length < 2 ^ 64)
    (hK' : K'.length < 2 ^ 64) (hS : S.length < 2 ^ 64) (hS' : S'.length < 2 ^ 64)
    (hn : nonce.length < 2 ^ 64) (hn' : nonce'.length < 2 ^ 64)
    (bK : Bytes K) (bS : Bytes S) (bn : Bytes nonce) (bK' : Bytes K') (bS' : Bytes S')
    (bn' : Bytes nonce') (h : encode (streamIn K S nonce) = encode (streamIn K' S' nonce')) :
    K = K' ∧ S = S' ∧ nonce = nonce' :=
  streamIn_inj hK hK' hS hS' hn hn' (encode_injective
    (append_bytes (keyblock_bytes bK) (append_bytes (enc_bytes bS) (enc_bytes bn)))
    (append_bytes (keyblock_bytes bK') (append_bytes (enc_bytes bS') (enc_bytes bn'))) h)

/-! ## V8: the keystream, the XOF's prefixes, and the AEAD recipe -/

theorem emit_length (s : St P127) : (emit s).length = 30 := by
  simp only [emit, List.length_append, leBytes_length]

theorem squeezeBlocks_length : ∀ (k : Nat) (s : St P127), (squeezeBlocks k s).length = 30 * k
  | 0, _ => rfl
  | k + 1, s => by
    simp only [squeezeBlocks, List.length_append, emit_length, squeezeBlocks_length k (perm s)]
    omega

theorem squeeze_length (n : Nat) (s : St P127) : (squeeze n s).length = n := by
  simp only [squeeze, List.length_take, squeezeBlocks_length]
  omega

/-- More output blocks extend fewer. -/
theorem squeezeBlocks_prefix : ∀ (k k' : Nat) (s : St P127), k ≤ k' →
    squeezeBlocks k s = (squeezeBlocks k' s).take (30 * k)
  | 0, _, _, _ => by simp [squeezeBlocks]
  | k + 1, 0, _, h => by omega
  | k + 1, k' + 1, s, h => by
    simp only [squeezeBlocks]
    rw [squeezeBlocks_prefix k k' (perm s) (by omega)]
    rw [show 30 * (k + 1) = (emit s).length + 30 * k by rw [emit_length]; omega]
    rw [List.take_length_add_append]

/-- **V8a.**  The unbounded XOF's shorter outputs are prefixes of its longer ones. -/
theorem xofU_prefix (S M : List Nat) {n n' : Nat} (h : n ≤ n') :
    xofU S M n = (xofU S M n').take n := by
  simp only [xofU, squeeze]
  generalize absorbAll (iv .xof 0) (xofIn S M) = s
  rw [List.take_take, Nat.min_eq_left h,
    squeezeBlocks_prefix ((n + 29) / 30) ((n' + 29) / 30) s (by omega), List.take_take]
  congr 1
  omega

/-- Bytewise XOR. -/
def xorBytes (x y : List Nat) : List Nat := List.zipWith (· ^^^ ·) x y

theorem xorBytes_length (x y : List Nat) : (xorBytes x y).length = min x.length y.length := by
  simp only [xorBytes, List.length_zipWith]

theorem xorBytes_xorBytes : ∀ (x y : List Nat), x.length ≤ y.length →
    xorBytes (xorBytes x y) y = x
  | [], _, _ => rfl
  | _ :: _, [], h => by simp at h
  | a :: x, b :: y, h => by
    simp only [xorBytes, List.zipWith_cons_cons, List.cons.injEq]
    refine ⟨by rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero], ?_⟩
    exact xorBytes_xorBytes x y (by simp only [List.length_cons] at h; omega)

/-- `MonsterAEAD-1.0`, the customization string of the recipe's two derived keys. -/
def aeadS : List Nat := [0x4d, 0x6f, 0x6e, 0x73, 0x74, 0x65, 0x72, 0x41, 0x45, 0x41, 0x44, 0x2d, 0x31, 0x2e, 0x30]

/-- The recipe's two keys: KDF(K, info `enc`) and KDF(K, info `mac`). -/
def aeadKeys (K : List Nat) : List Nat × List Nat :=
  (kdf K aeadS [] [0x65, 0x6e, 0x63] 32, kdf K aeadS [] [0x6d, 0x61, 0x63] 32)

/-- The tag: MAC(k_mac, enc(nonce) ‖ enc(ad) ‖ ct), 32 bytes. -/
def aeadTag (km nonce ad ct : List Nat) : List Nat := mac km [] (enc nonce ++ enc ad ++ ct) 32

/-- **MonsterAEAD-1.0** encryption: nonce (16) ‖ ciphertext ‖ tag (32). -/
def aeadEncrypt (K nonce pt ad : List Nat) : List Nat :=
  let ct := xorBytes pt (stream (aeadKeys K).1 [] nonce pt.length)
  nonce ++ ct ++ aeadTag (aeadKeys K).2 nonce ad ct

/-- Decryption: verify the tag, then decrypt; `none` if the packet does not authenticate. -/
def aeadDecrypt (K packet ad : List Nat) : Option (List Nat) :=
  if packet.length < 48 then none else
  let nonce := packet.take 16
  let ct := (packet.drop 16).take (packet.length - 48)
  let tag := packet.drop (packet.length - 32)
  if aeadTag (aeadKeys K).2 nonce ad ct = tag then
    some (xorBytes ct (stream (aeadKeys K).1 [] nonce ct.length))
  else none

/-- Decrypting a well-formed packet recomputes its tag and undoes the keystream. -/
theorem aeadDecrypt_packet (K nonce ct ad : List Nat) (hn : nonce.length = 16) :
    aeadDecrypt K (nonce ++ ct ++ aeadTag (aeadKeys K).2 nonce ad ct) ad =
      some (xorBytes ct (stream (aeadKeys K).1 [] nonce ct.length)) := by
  have htag : (aeadTag (aeadKeys K).2 nonce ad ct).length = 32 := squeeze_length _ _
  generalize hT : aeadTag (aeadKeys K).2 nonce ad ct = T at htag
  have hlen : (nonce ++ ct ++ T).length = ct.length + 48 := by
    simp only [List.length_append, hn, htag]; omega
  have h1 : (nonce ++ ct ++ T).take 16 = nonce := by
    rw [List.append_assoc, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  have h2 : ((nonce ++ ct ++ T).drop 16).take (ct.length + 48 - 48) = ct := by
    rw [Nat.add_sub_cancel, List.append_assoc, List.drop_append_of_le_length (by omega),
      List.drop_of_length_le (by omega), List.nil_append, List.take_append_of_le_length (by omega),
      List.take_of_length_le (by omega)]
  have h3 : (nonce ++ ct ++ T).drop (ct.length + 48 - 32) = T := by
    rw [show ct.length + 48 - 32 = (nonce ++ ct).length by
      simp only [List.length_append, hn]; omega, List.drop_append_of_le_length (by omega),
      List.drop_of_length_le (by omega), List.nil_append]
  unfold aeadDecrypt
  simp only [hlen, h1, h2, h3]
  rw [if_neg (by omega), if_pos hT]

/-- **V8b.**  Decryption inverts encryption. -/
theorem aead_correct (K nonce pt ad : List Nat) (hn : nonce.length = 16) :
    aeadDecrypt K (aeadEncrypt K nonce pt ad) ad = some pt := by
  have hks : (stream (aeadKeys K).1 [] nonce pt.length).length = pt.length := squeeze_length _ _
  have hct : (xorBytes pt (stream (aeadKeys K).1 [] nonce pt.length)).length = pt.length := by
    rw [xorBytes_length, hks, Nat.min_self]
  simp only [aeadEncrypt]
  rw [aeadDecrypt_packet K nonce _ ad hn, hct, xorBytes_xorBytes pt _ (Nat.le_of_eq hks.symm)]

end MonsterHash.V10.Modes
