/-
All 18 published MonsterHash v0.8 test vectors (python/tests/reference_v08.json),
checked against the Lean model at build time with `#guard`.  Each vector runs
twice: through the repaired round (the one Theorem A proves bijective) and through
the round exactly as shipped.  Both reproduce every vector: the repair only
changes inputs where an XOR lands exactly on p, and none of these do.

Inputs are rebuilt from their definitions in monster_hash_v08.py `__main__`.
-/
import MonsterHash.Hash

namespace MonsterHash.KAT
open MonsterHash.Hash

/-- The bytes of an ASCII string. -/
def ascii (s : String) : List Nat := s.toList.map Char.toNat

def in_empty : List Nat := []
def in_a : List Nat := ascii "a"
def in_abc : List Nat := ascii "abc"
def in_block8 : List Nat := ascii "12345678"
def in_block9 : List Nat := ascii "123456789"
def in_msg : List Nat := ascii "Modular Time Field Theory - MonsterCoin whitepaper test"
def in_zeros64 : List Nat := List.replicate 64 0
def in_seq200 : List Nat := List.range 200
def in_buf4k : List Nat := (List.range 4096).map (fun i => (i * 167 + 13) % 256)

-- empty / 256
#guard digest in_empty 256 ==
  0x67d291f5d94942077c4f24adf74e437e5f2fd0dd22d2e5f2a4178075e9b54b6f
#guard digestShipped in_empty 256 ==
  0x67d291f5d94942077c4f24adf74e437e5f2fd0dd22d2e5f2a4178075e9b54b6f
-- empty / 512
#guard digest in_empty 512 ==
  0xb01eabb5587e3b319f39488581268db5ed3049b4307def4c0bba58b3cb59b594f3161d96a5b82a9a682e38d702d7a5a934880014cd2c92394f69e4a8609bcdde
#guard digestShipped in_empty 512 ==
  0xb01eabb5587e3b319f39488581268db5ed3049b4307def4c0bba58b3cb59b594f3161d96a5b82a9a682e38d702d7a5a934880014cd2c92394f69e4a8609bcdde
-- a / 256
#guard digest in_a 256 ==
  0x84cd04d08ec2907a402c416c8cdd981692da7808a15b05f163c3abd8f6da9bb1
#guard digestShipped in_a 256 ==
  0x84cd04d08ec2907a402c416c8cdd981692da7808a15b05f163c3abd8f6da9bb1
-- a / 512
#guard digest in_a 512 ==
  0x044b735c341114f51592eb8f17e2c7e42226da2584cec08ed4547f65fba4e26dd03e787114b462163508c892ac16c0aca89e5472e6100cab63abefb44bcbbb60
#guard digestShipped in_a 512 ==
  0x044b735c341114f51592eb8f17e2c7e42226da2584cec08ed4547f65fba4e26dd03e787114b462163508c892ac16c0aca89e5472e6100cab63abefb44bcbbb60
-- abc / 256
#guard digest in_abc 256 ==
  0x115d281b648c288a7b0a51ab34d19d5fb3ba72e281a0ba6fc9ef3e6e37df8caa
#guard digestShipped in_abc 256 ==
  0x115d281b648c288a7b0a51ab34d19d5fb3ba72e281a0ba6fc9ef3e6e37df8caa
-- abc / 512
#guard digest in_abc 512 ==
  0xe8c75787f01c57fc35192df968bbd2f6665bf9b2345405545da4787485c3869ac6e34ddfd5474f08498bf3a59f927af65fec510c20bee96df716358a083eebcd
#guard digestShipped in_abc 512 ==
  0xe8c75787f01c57fc35192df968bbd2f6665bf9b2345405545da4787485c3869ac6e34ddfd5474f08498bf3a59f927af65fec510c20bee96df716358a083eebcd
-- block8 / 256
#guard digest in_block8 256 ==
  0x23fefc0aaa46de4ec88224b9fb16cf53040b3480e42f8d2f4fc9d869f208c6d9
#guard digestShipped in_block8 256 ==
  0x23fefc0aaa46de4ec88224b9fb16cf53040b3480e42f8d2f4fc9d869f208c6d9
-- block8 / 512
#guard digest in_block8 512 ==
  0xfedc56933d3c218816392b82249747577aa6f362e8daa5e26d7580fd240f1c54a6a9872c54ade3aa2886a8e8564938c77278b29dae47e1c8bf225edd647d68d1
#guard digestShipped in_block8 512 ==
  0xfedc56933d3c218816392b82249747577aa6f362e8daa5e26d7580fd240f1c54a6a9872c54ade3aa2886a8e8564938c77278b29dae47e1c8bf225edd647d68d1
-- block9 / 256
#guard digest in_block9 256 ==
  0x7f54a00ce396278514681ca5e38edc43da7335961e07d63246ae55bc7ae4ed85
#guard digestShipped in_block9 256 ==
  0x7f54a00ce396278514681ca5e38edc43da7335961e07d63246ae55bc7ae4ed85
-- block9 / 512
#guard digest in_block9 512 ==
  0xa62ee2d91fafc1fe90871b9efaf4ba705b381be356bc7d0692ffaaabfd7b2bea59cc30bf68ace9ee370a648327aeb241850cf153245df0fa4e5988c8dee4633c
#guard digestShipped in_block9 512 ==
  0xa62ee2d91fafc1fe90871b9efaf4ba705b381be356bc7d0692ffaaabfd7b2bea59cc30bf68ace9ee370a648327aeb241850cf153245df0fa4e5988c8dee4633c
-- msg / 256
#guard digest in_msg 256 ==
  0x4f9da91dafb333ebac79c5b274cf87430b08e8e01674daccfe0fe9602b682e41
#guard digestShipped in_msg 256 ==
  0x4f9da91dafb333ebac79c5b274cf87430b08e8e01674daccfe0fe9602b682e41
-- msg / 512
#guard digest in_msg 512 ==
  0x655a8dcb083d224f7a910d2a5fdc7c52700e68ac43e327390d1c9960910a128925266d7cc45ee22542748ca0dd72bf4243d2da3e0eb9bf2a755157c28ad9c7b3
#guard digestShipped in_msg 512 ==
  0x655a8dcb083d224f7a910d2a5fdc7c52700e68ac43e327390d1c9960910a128925266d7cc45ee22542748ca0dd72bf4243d2da3e0eb9bf2a755157c28ad9c7b3
-- zeros64 / 256
#guard digest in_zeros64 256 ==
  0x1ffc985b09a970e3fa745f4735fa82ab6d3d44b1b814237d4f1df3cd971d7d44
#guard digestShipped in_zeros64 256 ==
  0x1ffc985b09a970e3fa745f4735fa82ab6d3d44b1b814237d4f1df3cd971d7d44
-- zeros64 / 512
#guard digest in_zeros64 512 ==
  0x51995a410417b1dd4a93a1bc255c001c67a52a5b4cfcc8258ac576ae00c721dbb2de63acc71b4884e135c5c54d0bb240aef8375c216874e1a79a9786bbd20742
#guard digestShipped in_zeros64 512 ==
  0x51995a410417b1dd4a93a1bc255c001c67a52a5b4cfcc8258ac576ae00c721dbb2de63acc71b4884e135c5c54d0bb240aef8375c216874e1a79a9786bbd20742
-- seq200 / 256
#guard digest in_seq200 256 ==
  0x84dfdbe6679c6925550bff2b51f37ade1a4e42a8c3aef7678c75ef957ee5a9c7
#guard digestShipped in_seq200 256 ==
  0x84dfdbe6679c6925550bff2b51f37ade1a4e42a8c3aef7678c75ef957ee5a9c7
-- seq200 / 512
#guard digest in_seq200 512 ==
  0xebe8812518d193f2c082ccb231410a7204a4f7d4a58aa6e65c704c0c3b1c0682912fb053b57bfd7ee001c1bde55ab591dae2c466e102068a57693ad03ed5927a
#guard digestShipped in_seq200 512 ==
  0xebe8812518d193f2c082ccb231410a7204a4f7d4a58aa6e65c704c0c3b1c0682912fb053b57bfd7ee001c1bde55ab591dae2c466e102068a57693ad03ed5927a
-- buf4k / 256
#guard digest in_buf4k 256 ==
  0x414351b07f436cc9895f279bd360e247151e17b1b5f744ca3a50c072bd129ca0
#guard digestShipped in_buf4k 256 ==
  0x414351b07f436cc9895f279bd360e247151e17b1b5f744ca3a50c072bd129ca0
-- buf4k / 512
#guard digest in_buf4k 512 ==
  0x41ff97cdbe41e51cfd0ce2794a457ad01c30aa3ce54baea61a3481b6c6cad41c479005129e43dfb213103c2d51a2433c3250e15f858706203e2157d5614f0ba2
#guard digestShipped in_buf4k 512 ==
  0x41ff97cdbe41e51cfd0ce2794a457ad01c30aa3ce54baea61a3481b6c6cad41c479005129e43dfb213103c2d51a2433c3250e15f858706203e2157d5614f0ba2

end MonsterHash.KAT
