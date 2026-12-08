# MonsterHash-521 — High-Security Tier (Draft)

Draft of 7 December 2026. The tier keeps MonsterHash v1.0's construction (`SPEC-v1.0.md`) and moves it to the field of NIST P-521. Decided on 7 December: a 2²⁵⁶ security claim, 29 rounds, and a 64-byte digest with a 32-byte option.

## Status and summary

MonsterHash-521 is v1.0 over 𝔽ₚ with p = 2⁵²¹ − 1. Everything not listed below is as in v1.0: the state, the round, the fold, the cross-mix and its constants, the repaired XOR, the key derivation, the padding rule and the sponge. v1.0's modes (XOF, MAC, KDF, keystream and authenticated encryption) are not yet defined for this tier.

| Parameter | MonsterHash-521 | v1.0 |
| --- | --- | --- |
| Field | p = 2⁵²¹ − 1 | p = 2¹²⁷ − 1 |
| Rate | 2 words (a, b), 130 message bytes per block | 2 words, 30 bytes per block |
| Capacity | 2 words (c, d), 1042 bits | 254 bits |
| Rounds per permutation call | 29 | 16 |
| Round keys | 29 fixed keys, derived as v1.0's | 16 |
| Rotation amounts | 5 to 516 bits | 5 to 122 bits |
| Digest | 64 bytes, or 32 as an option | 32 bytes |
| Security claim | 2²⁵⁶, or 2¹²⁸ with the 32-byte option | 2¹²⁷ |
| Cost per block | about 36 times v1.0 | 1 |

Why:

- **The claim.** 2²⁵⁶ is the usual top tier: AES-256, SHA-512, P-521. The capacity alone would allow 2⁵²¹, but the same estimate asks 55 rounds for it, and leans even further on extrapolation.
- **The digest.** 64 bytes give 2²⁵⁶ against collisions, the claim. The 32-byte option has SHA-256's size. Written in hex, the two digests take 128 and 64 characters, like SHA-512's and SHA-256's.
- **The cost.** A 521-bit word takes nine 64-bit limbs instead of two, so a multiplication costs about 20 times more. With 29 rounds instead of 16, a block costs about 36 times more.

## Notation and encodings

As in v1.0, with these changes:

- p = 2⁵²¹ − 1, and the fold's centre is m = (p − 1)/2 = 2⁵²⁰ − 1.
- Sixty-five bytes give a number below 2⁵²⁰ < p, so they form a word with no reduction.
- ⊕ and rotl act on 521-bit representatives.

## The permutation

P applies R = 29 rounds, i = 0, …, 28. Each is v1.0's round with 521-bit words: the SL(2) step, four Feistel steps, the cross-mix with constants 196883, 744, 143 and 168, and the rotation. The rotation is a ← rotl(a, sᵢ) and d ← rotl(d, 521 − sᵢ): multiplication by 2^sᵢ and by 2^(521 − sᵢ). The fold and the repaired XOR are unchanged, so every step is invertible and P is a permutation of (𝔽ₚ)⁴.

## Round keys

Round i uses:

- rkᵢ = (RC[i mod 13] ⊕ i·φ) mod 2⁶⁴, as in v1.0, for i = 0, …, 28. The first 16 are v1.0's keys.
- Mᵢ = Sᵘ·Tᵗ, with u and t as in v1.0.
- sᵢ = (⌊rkᵢ / 2¹⁸⌋ mod 512) + 5, so 5 ≤ sᵢ ≤ 516.

| Round | rkᵢ (hex) | Mᵢ | sᵢ |
| --- | --- | --- | --- |
| 0 | 000058b90bfbea0f | [[1, 64132], [0, 1]] | 259 |
| 1 | 9e372406f2718d11 | [[−1, −25413], [0, −1]] | 161 |
| 2 | 3c6e4200e824d1e5 | [[−1, −13434], [0, −1]] | 14 |
| 3 | daa63f4b77249b0a | [[0, 1], [−1, −9923]] | 462 |
| 4 | 78dce40a285943ac | [[0, −1], [1, 20716]] | 27 |
| 5 | 171527f8c2aa1e8d | [[−1, −34724], [0, −1]] | 175 |
| 6 | b54c2a7a1b1c8803 | [[1, 8705], [0, 1]] | 204 |
| 7 | 5384e0b0bff9eb29 | [[−1, −31435], [0, −1]] | 515 |
| 8 | f1ba46fee5c75e47 | [[1, 55186], [0, 1]] | 374 |
| 9 | 8ff838bfdf4e1779 | [[−1, −34271], [0, −1]] | 472 |
| 10 | 2e7b7d751a49f309 | [[−1, −31939], [0, −1]] | 151 |
| 11 | ce657a8f8e85134d | [[−1, −17620], [0, −1]] | 422 |
| 12 | 66bb4b26effb662c | [[0, −1], [1, 55692]] | 515 |
| 13 | 08d176d27d33a71e | [[0, 1], [−1, −59848]] | 337 |
| 14 | a708f59b7b293822 | [[0, 1], [−1, −19977]] | 207 |
| 15 | 454090ac63ed6cf4 | [[0, −1], [1, 23358]] | 256 |
| 16 | e377c9f0fe5c2e65 | [[−1, −2970], [0, −1]] | 412 |
| 17 | 81ae17bea6828e9d | [[−1, −41896], [0, −1]] | 421 |
| 18 | 1fe6c86d4de2cb9e | [[0, 1], [−1, −45800]] | 381 |
| 19 | be1ef8e6922555f2 | [[0, 1], [−1, −21885]] | 142 |
| 20 | 5c5536df35213e1e | [[0, 1], [−1, −20360]] | 333 |
| 21 | fa8d77026e889356 | [[0, 1], [−1, −9430]] | 423 |
| 22 | 98cf0aca56b6e20a | [[0, 1], [−1, −47235]] | 434 |
| 23 | 36aa53e18d100e38 | [[0, −1], [1, 911]] | 329 |
| 24 | d7342914184de652 | [[0, 1], [−1, −31125]] | 24 |
| 25 | 7f481c8a76c0a8dd | [[−1, −10808], [0, −1]] | 437 |
| 26 | 11a2046fe66b702d | [[−1, −56332], [0, −1]] | 415 |
| 27 | afd98b2fe1e0e733 | [[1, 14797], [0, 1]] | 125 |
| 28 | 4e11e13bfa95bb83 | [[1, 28385], [0, 1]] | 170 |

Negative entries mean p minus that number. Every key meets the conditions of the Lean theorems, and no two rounds share a key.

## The sponge

1. **Initial value.** (a, b, c, d) = (0, 0, T, L). T is the 15 ASCII bytes of `MonsterHash-521` read little-endian, 0x3132352d68736148726574736e6f4d. L is the digest length in bytes, 64 or 32, so the two lengths give unrelated digests.
2. **Padding.** Append one byte 0x01, then zero bytes until the length is a multiple of 130.
3. **Encoding.** Each 130-byte block gives two words: bytes 0–64 and bytes 65–129, each read little-endian.
4. **Absorbing.** For each block (x, y): a ← a + x and b ← b + y, mod p. Then apply P.
5. **Digest.** After the last block, output the low L/2 bytes of a, then the low L/2 bytes of b, little-endian: 64 bytes, or 32.

The padding is sponge-compliant, proved in Lean as for v1.0. The digest keeps the low 256 bits of each rate word, or 128 with the 32-byte option. Since p is within 1 of 2⁵²¹, those bits are within about 2⁻²⁶⁵ of uniform whenever a and b are.

## Security

The picture is v1.0's, in a larger field. With p² ≈ 2¹⁰⁴² inner states, the sponge bound puts generic attacks on the construction at about 2⁵²¹ calls. The digest then sets the claim. Collisions cost about 2²⁵⁶ calls with 64 bytes, and 2¹²⁸ with 32. Preimages cost about 2⁵¹², and 2²⁵⁶. The tier claims 2²⁵⁶ for collisions, preimages and second preimages, or 2¹²⁸ with the 32-byte option; the round count is set for that claim.

**Proved in Lean at 2⁵²¹ − 1.**

| Property | Result | Lean |
| --- | --- | --- |
| Modulus | 2⁵²¹ − 1 is prime, by a kernel-checked certificate | `P521_prime` |
| Invertibility | every round, and P, is a bijection of (𝔽ₚ)⁴ | `V521.key_valid`, `V521.perm_injective`, `V521.perm_surjective` |
| Fold, differences | maximum differential probability exactly 1/p = 2⁻⁵²¹ | `m521_fold_differential` |
| Fold, outputs | no output has more than 6 preimages | `m521_fold_preimages` |
| Two rounds | every trail has at most 1536 right pairs among p⁴ ≈ 2²⁰⁸⁴ states | `m521_two_round_bound` |
| Whole permutation | every trail has at most 1536 right pairs | `V521.perm_trail_bound` |
| Linear trails | at least 2 active folds per round, so 58 over 29 rounds | `chain_active` |
| Feistel steps | as in v1.0: two steps keep no line or hyperplane, three keep nothing, four keep no line or hyperplane | `m521_two_steps`, `m521_three_steps`, `m521_four_steps` |
| Invariant subspaces | no round maps a hyperplane, a plane or a line onto one of the same kind, XOR included | `V521.round_no_hyperplane`, `V521.round_no_plane`, `V521.round_no_line` |
| Padding | injective, the last block is never zero, and the two digest lengths start from different states | `V521.decode_encode`, `V521.encode_last_ne_zero`, `V521.IV_inj` |

The plane case needs two facts about this prime, both checked in Lean: the repaired XOR's slice facts at 521 bits (`slices_key521`), and the exceptional lines of Theorem K (`excOK_521`).

**Not proved,** as in v1.0: differentials, which sum over many trails; algebraic attacks, estimated in the next section; and side channels.

## Round count

Twenty-nine rounds, from v1.0's estimate (the Round count section of `SPEC-v1.0.md`) with a 2²⁵⁶ target (`experiments/round_count/e6_tier521.py`). The generic attack costs 2²⁵⁶ calls of 29 rounds, about 2^265.3 field operations. The attack's work, in log₂ field operations:

| Rounds | Signs guessed | Every sign free |
| --- | --- | --- |
| 18 | 263.5 | 174.5 |
| 19 | 278.4 | 184.4 |
| 27 | 397.8 | 263.8 |
| 28 | 412.8 | 273.8 |
| 29 | 427.8 | 283.8 |

Nineteen rounds reach the claim. If every fold sign came free, 28 would. v1.0's rule takes the second count plus one round, which gives 29. The same rule gives v1.0's 16 rounds at 2¹²⁷, and would give 55 for the full 2⁵²¹.

**Limits.** As in v1.0: one attack family, measured at small sizes, with the XORs removed. The extrapolation is also longer: D was measured up to 16,384 and the degrees computed exactly up to 5 rounds, while the estimate now reaches 2²⁶⁵.

## Test vectors

The Python reference (`reference/monsterhash_521.py`) computes these vectors, and the Lean model reproduces every one. The kernel re-checks three: the permutation of the zero state and both digests of the empty message. The messages cover the block boundaries: 129 bytes pad to one block, 130 and 131 bytes to two.

Digests, as hex bytes in output order:

```csv
message,bytes,digest (64 bytes)
(empty),0,b2784f01137509fa94b6ef583daf2f44b93fe8ebc9990c34c1f7c8e8204362bb9a6cd6d1390c5fe1a928b708ba8e72492a37c956c14915d2a52b5d5e6204bd74
abc,3,49955e8a861d75fd7b056db99f53631e66da8d9db2cd54c6355626e6b405d6efcdbc61aa43e5362bd96e967d1c437a59341534a4e5ab13652787579a63314292
MonsterHash,11,342b134950e5dd0938805d48b3ee74843c0a79ebe1d3635621c4b5ecc3cf36cd626bfb6367ac99041a00657fb296f877154ed3f45c3270a9a5c5e9a77d493dae
bytes 00..80,129,ace8ab4c382f89b0948494df1ba3db38c613294359f0772d8af72f544a18c9371ed368263f3a96167ec9cd3f1681ef1d2d1ffccb55bfc1f7a46a05b86a75204c
bytes 00..81,130,adc4467e5fbe44b14600c0502cd783dfef0d996d9efcc8f0d4cd1e3271be7f706c15236b2262618d5797c90aa0c334a350b907cf2b0a6eb2dd503fb3a0741489
bytes 00..82,131,294263979ddb2840952ee5b2086eae15d0043f94b70e8a0b921bac6b666d8213ded5707096cd55e032818102775700bb3121ce1d666a1def9400d05b7106aeb7
byte i = i mod 256,260,7629b18a259378532c98a6b33f33c96a05a78cfbd6fa933bc488360e05524f5fc8d25b30e195d6418b82d5599f0b11930efb099f222d575e348728ed3c9aa7e8
The quick brown fox jumps over the lazy dog,43,6428f9c7470f350485ba93bc87f47c9da46106ec9dc07d242039e742e383adb75418e8fad3d3cf2f29186284e3277971a1500844e4b68911a7a5d2706817afd9
byte i = i mod 251,1000,b6017e74c70f9e1c10c29ccb29fde37414b40b10e779847b804d3e72fe09cd3ab1d3671040de93ee78c9991c89070a80576d50ed35510adfd71c156866e5bf4a
```

The 32-byte option:

```csv
message,bytes,digest (32 bytes)
(empty),0,91b9ff9d04b369982a1e1a2e11cbf16e3230616af4be7a2e178019aec46e2656
abc,3,c7772ac9d34ca8eb674da83eeebb801c1edf76cfea6da9772108a74eae79daff
MonsterHash,11,a6b493e0c85c5114265e59692d2ff6df2381af7562bc695bdd68701c52a0777c
bytes 00..80,129,bd978eb37148d41a492a143980bce944d06470646082f288ba4c23213d4a9d9b
bytes 00..81,130,a6cf88aa4981cb014ef613f8e451f4f29a1699b5cd4d0c2359bcb13a1c15bea7
bytes 00..82,131,7b9f174c448a5c08537b19a208e80f8e4a50c1676e9a16a17fdb99253d599829
byte i = i mod 256,260,357553a3ee0afb66d3fe5c016e4eae20160f3e33b9389db146a88bc622bd55eb
The quick brown fox jumps over the lazy dog,43,c1614d46db572c638ea95e820adea545dfd5d14e2934d94b79b584cd8a44da16
byte i = i mod 251,1000,e6cee1603ca23f3a8350f7faae38a4369da94d06c94ce6968e6c1112fe388678
```

The permutation alone, words as hex numbers:

```csv
input,a,b,c,d
zero state,42acf1e91f274c50ea286b340545b692f49bbd7f84ada4456a6b327f2b75ef31b82f57abfb1e471b2ec2ce0de0b7d967602057e02902f6581430ef8c76387be57,3ef7bb29a41a80d639330a7682dce1c0b26193b9ac4e8d36efc44a821b0db7ef08e42105a430bfcb57a307e0c6323db3ff1bc222335a03e83faad7e442319b2440,509f429fccf365b185a7e9202f9ed78b9bc2c99817312329bf10dd8a0edc497c775b9e621923f53634c3807d448aea5ade89108aeca7538b5c638158c11b133960,5c5209311acf72d4c886f09d4a244c59048f5d7c5ec97a02859e7df59c297fadd050bf840214e86dcd5c884085bc4dc7470ec906ed51e3e7a6bb0f8ba837385fb4
IV (64-byte digest),1a3b05a86f337232264188d0b79d82eab180eaeb90b6ff8df7ac49460f8acdcb2526bc05ec3135a7abed55d9e7173a6449faaa39615866167bc40bfcd8ae5b7a15e,1be3547d208ba4f371e7685dea7d24d5886788c58036db60cec875732669540955111ea186fd766718ce0742cc7d2926fdff9791377723382d4de962b61840124c0,95309d9a21c3ea485b5c65d1547af58fd28561e1a1d9a5ba08e15ee3cfd9fdc7382ad9bff24ed576af162dd28f8e29aa9937eee6ef5ce181d075fde0354760dfef,5b9f77f11c9e2425f203b196a6f201c5014f54837e8eb72aeb1e29eb42a0c3a36b775fe942d5ec177a6ee593dc00614861a57ef91a9f60636075909f2a53d904da
```

`reference/kat_521.json` holds the same vectors with the round keys and matrices.

## The Lean model

`V521.lean` defines everything in this spec, and `KAT521.lean` checks the vectors. `M521.lean` and `Tier521.lean` prove the theorems at 2⁵²¹ − 1. Every audited theorem rests only on Lean's three standard axioms, with no `sorry` and no `native_decide`.

| | Statement | Lean name |
| --- | --- | --- |
| T1 | 2⁵²¹ − 1 is prime | `P521_prime` |
| T2 | The round keys are v0.8's `derive_round_key` with the message block set to 0; every one is valid, and no two are equal | `rk_eq_derive`, `key_valid`, `keys_distinct` |
| T3 | Each round computed with bit rotations equals the general round at its key, and P is a bijection | `roundBits_eq`, `perm_injective`, `perm_surjective` |
| T4 | Decoding recovers every byte string, every message gives at least one block, the last block is never zero, and different digest lengths start from different states | `decode_encode`, `encode_injective`, `encode_ne_nil`, `encode_last_ne_zero`, `IV_inj` |
| T5 | Every trail through P has at most 1536 right pairs, and no round of P maps a hyperplane, plane or line onto one of the same kind | `perm_trail_bound`, `round_no_hyperplane`, `round_no_plane`, `round_no_line` |
| T6 | The model reproduces the reference's 20 vectors, 3 of them inside the kernel | `KAT.kat_perm_zero`, `KAT.kat_empty`, `KAT.kat_empty32` |

## Porting to monstercore

A port is correct when it reproduces every vector in `reference/kat_521.json`.

1. **Field arithmetic.** Keep each word in nine 64-bit limbs, below p. A product has 1042 bits. Write it as h·2⁵²¹ + l and add h + l, since 2⁵²¹ ≡ 1 (mod p); one conditional subtraction of p finishes. A permutation call needs 435 full multiplications (3 per fold call, 5 fold calls per round, 29 rounds) and 174 by small constants.
2. **Constant time, round keys and rotations:** as in v1.0, with 521-bit rotations and the 29 keys above.
3. **Encoding.** Read 65 bytes little-endian into a word. Write the digest as the low L/2 bytes of a, then of b, little-endian.
4. **Tests.** Port `kat_521.json` as unit tests, together with the inverse-permutation round trip from the Python self-test.
