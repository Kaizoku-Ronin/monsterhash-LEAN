/-
The complete MonsterHash v0.8 digest, as an executable Lean function.

This ties the formal model to the real hash: `KAT.lean` checks it against
all 18 published test vectors in python/tests/reference_v08.json, and one
vector is re-checked here by the Lean kernel itself.

The round constants are copied from reference_v08.json ("round_constants"),
so the float computation that produces them in Python is not re-modelled.
-/
import MonsterHash.V08

namespace MonsterHash.Hash
open MonsterHash MonsterHash.Fold MonsterHash.V08
open MonsterHash.Round (St)

def RC : List Nat :=
  [0x58b90bfbea0f, 0x5dbf8d3bf104, 0xb17216b029cf, 0x52670afbef35, 0x102efd570b3f8,
   0x4767bede72e4, 0xf022e0a2607d, 0xb4a2c4f08fba, 0x18b351f94beef, 0xb7f3aa6d04bc4,
   0x51bc4be2a12bdb, 0x2074077f6b647aa, 0xc22ff971886b6d0]

def GOLDEN : Nat := 0x9E3779B97F4A7C15
def M64 : Nat := 0xFFFFFFFFFFFFFFFF
def STRUCTURAL : List Nat := [143, 168, 196883, 1093, 3511, 78, 744]

/-- `derive_round_key_v07` -/
def deriveRoundKey (rc r block : Nat) : Nat :=
  let hi := (block >>> 32) &&& 0xFFFFFFFF
  let lo := block &&& 0xFFFFFFFF
  let m := bsFold (Fin.ofNat P61 (hi + P61 / 2) : F) (Fin.ofNat P61 (lo + P61 / 2))
  let mix := ((m.1.val ^^^ m.2.val) * GOLDEN) &&& M64
  (rc ^^^ (r * GOLDEN) ^^^ mix) &&& M64

/-- `_absorb`, parameterised by the round function. -/
def absorbWith (rnd : Nat → St P61 → St P61) (s : St P61) (block : Nat) : St P61 :=
  let hi := (block >>> 32) &&& 0xFFFFFFFF
  let lo := block &&& 0xFFFFFFFF
  let s0 : St P61 :=
    ⟨Fin.ofNat P61 (s.a.val ^^^ (hi * 2654435761)), Fin.ofNat P61 (s.b.val ^^^ (lo * 2246822519)),
     Fin.ofNat P61 (s.c.val ^^^ (hi * 3266489917)), Fin.ofNat P61 (s.d.val ^^^ (lo * 668265263))⟩
  (List.range 13).foldl (fun st r => rnd (deriveRoundKey (RC.getD (r % 13) 0) r block) st) s0

/-- `_squeeze`, one output word per step. -/
def squeezeWith (rnd : Nat → St P61 → St P61) : Nat → Nat → St P61 → List Nat
  | 0, _, _ => []
  | n + 1, i, s =>
    let k1 := STRUCTURAL.getD (i % 7) 0 ^^^ (i * 0xDEADBEEF)
    let k2 := STRUCTURAL.getD ((i + 3) % 7) 0 ^^^ ((i + 1) * 0xCAFEBABE)
    let s1 := rnd k2 (rnd k1 s)
    (((s1.a.val ^^^ s1.b.val) * 196883 + (s1.c.val ^^^ s1.d.val)) % (2 ^ 64 - 59) &&& M64) ::
      squeezeWith rnd n (i + 1) s1

/-- `_pad_and_block`: bytes → 64-bit big-endian blocks. -/
def beWord (bs : List Nat) : Nat := bs.foldl (fun acc x => acc * 256 + x) 0

def chunks8 : Nat → List Nat → List Nat
  | 0, _ => []
  | fuel + 1, bs => if bs.isEmpty then [] else beWord (bs.take 8) :: chunks8 fuel (bs.drop 8)

def lenBytes (n : Nat) : List Nat := (List.range 8).reverse.map (fun i => (n >>> (8 * i)) % 256)

def padBlocks (data : List Nat) : List Nat :=
  let p := data ++ [0x80]
  let p := p ++ List.replicate ((8 - p.length % 8) % 8) 0
  let p := p ++ lenBytes data.length
  chunks8 p.length p

/-- `_init_state` = `S·T mod p` = `(0, -1, 1, 1)`. -/
def initSt : St P61 := ⟨0, -1, 1, 1⟩

def digestWith (rnd : Nat → St P61 → St P61) (data : List Nat) (ob : Nat) : Nat :=
  let s := (padBlocks data).foldl (absorbWith rnd) initSt
  let s := absorbWith rnd s ob
  (squeezeWith rnd (ob / 64) 0 s).foldl (fun acc w => acc * 2 ^ 64 + w) 0 % 2 ^ ob

/-- MonsterHash v0.8 with the repaired XOR (a bijective round). -/
def digest (data : List Nat) (ob : Nat) : Nat := digestWith permute data ob

/-- MonsterHash v0.8 exactly as shipped. -/
def digestShipped (data : List Nat) (ob : Nat) : Nat := digestWith permuteShipped data ob

/-- **Kernel-checked test vector**: the repaired model reproduces the published
v0.8 digest of the empty message (256-bit). -/
theorem kat_empty_256 :
    digest [] 256 = 0x67d291f5d94942077c4f24adf74e437e5f2fd0dd22d2e5f2a4178075e9b54b6f := by
  decide +kernel

end MonsterHash.Hash
