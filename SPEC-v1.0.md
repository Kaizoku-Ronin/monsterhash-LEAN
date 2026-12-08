# MonsterHash v1.0 — Sponge Specification (Draft)

Draft of 3 December 2026. This file mirrors the spec doc, which stays the working copy until v1.0 is frozen.

## Status and summary

MonsterHash v1.0 is a true sponge: one fixed permutation of a four-word state over 𝔽ₚ with p = 2¹²⁷ − 1. The message is added into two words, the rate. The other two words, the capacity, are never touched by the message. The design was approved on 3 December 2026.

| Parameter | v1.0 | v0.8 |
| --- | --- | --- |
| Field | p = 2¹²⁷ − 1 | p = 2⁶¹ − 1 |
| State | 4 words (a, b, c, d) | 4 words (a, b, c, d) |
| Rate | 2 words (a, b), 30 message bytes per block | none: each block went into all 4 words |
| Capacity | 2 words (c, d), 254 bits | none |
| Round keys | 16 fixed keys from public constants | derived from each message block |
| Rounds per permutation call | 16 | 13 per block |
| Message injection | addition mod p | XOR with multipliers |
| Digest | 32 bytes: the rate words after the last call | 64-bit words from a separate squeeze |
| Generic security | about 2¹²⁷ for collisions, preimages and second preimages | no sponge bound applies |

Why each change:

- **One fixed permutation.** The Lean theorems are proved for a fixed sequence of round keys. In v0.8, two message blocks usually ran under different keys, which no theorem covered. In v1.0 every permutation call is the same function, so the theorems cover every pair of inputs in every pair of messages.
- **A capacity.** The sponge indifferentiability theorem of Bertoni, Daemen, Peeters and Van Assche (2008) then applies, conditional on the permutation, and gives the generic bound.
- **Addition instead of XOR.** Adding a block mod p is always invertible, so the XOR edge case that Theorem A repaired cannot occur in the mode.
- **The larger prime.** Every proved bound carries over to 2¹²⁷ − 1, where a two-round trail has probability at most about 2⁻⁴⁹⁷.

The generic level is 2¹²⁷, one bit short of 2¹²⁸. Earlier notes rounded it to 128 bits.

Two companions share the construction. v1.0's modes, XOF, MAC, KDF, keystream and MonsterAEAD-1.0, run the same permutation, each with its own tag in the capacity; `reference/monsterhash_modes.py` defines them, `V10Modes.lean` models them, and they ship in monstercore 0.6.0. MonsterHash-521 carries the construction to 2⁵²¹ − 1 with 29 rounds and a 64-byte digest, or 32 bytes as an option, and claims 2²⁵⁶ (`SPEC-v1.0-521.md`); it ships in monstercore 0.7.0.

## Notation and encodings

Every value is an element of 𝔽ₚ, p = 2¹²⁷ − 1, stored as its integer representative in [0, p). Bytes become numbers little-endian.

- **Word.** An element of 𝔽ₚ. +, − and × are taken mod p.
- **State.** Four words (a, b, c, d), read as the matrix [[a, b], [c, d]]. The rate is (a, b); the capacity is (c, d).
- **The fold's centre.** m = (p − 1)/2 = 2¹²⁶ − 1. For a word x, |x − m| is the integer x − m when x ≥ m, and m − x otherwise.
- **Bytes to a number.** Bytes b₀, b₁, …, bₖ₋₁ give Σ bⱼ·256ʲ. Fifteen bytes give a number below 2¹²⁰ < p, so they form a word with no reduction.
- **Bit operations.** ⊕ is bitwise XOR of 127-bit representatives. rotl(x, s) rotates the 127-bit representative of x left by s bits.

## The permutation

The permutation P applies R = 16 rounds, i = 0, …, 15. Each round is v0.8's round (`permute_v07`) with 127-bit words, under its own fixed key: a matrix Mᵢ and a rotation amount sᵢ (next section). Round i changes (a, b, c, d) in four steps.

1. **SL(2) step.** Multiply the state matrix by Mᵢ = [[m₀₀, m₀₁], [m₁₀, m₁₁]]: (a, b, c, d) ← (a·m₀₀ + b·m₁₀, a·m₀₁ + b·m₁₁, c·m₀₀ + d·m₁₀, c·m₀₁ + d·m₁₁).
2. **Feistel step,** four times: (a, b, c, d) ← (c, d, a + F₁(c, d), b + F₂(c, d)), where F = (F₁, F₂) is the fold below.
3. **Cross-mix,** in this order:
   - a′ = a + 196883·c + F₁(b, d)
   - b′ = XR(b, 744·d mod p)
   - c′ = c + 143·a′ + F₂(b, d)
   - d′ = XR(d, 168·b′ mod p)
4. **Rotation.** a ← rotl(a, sᵢ) and d ← rotl(d, 127 − sᵢ). As field operations these are multiplication by 2^sᵢ and by 2^(127 − sᵢ).

The fold:

```
F(x, y) = ( |x − m|² − |y − m|² + x ,  2·|x − m|·|y − m| + y )  mod p
```

The repaired XOR XR(x, X) is x ⊕ X, except that x stays in place when x ⊕ X = p. This is Theorem A's repair: XR(·, X) undoes itself, so the cross-mix is invertible. Every step is invertible, so P is a permutation of (𝔽ₚ)⁴.

## Round keys

The 16 round keys are fixed public constants. No message bit enters them. Round i uses

- rkᵢ = (RC[i mod 13] ⊕ i·φ) mod 2⁶⁴, where RC is v0.8's table of 13 round constants and φ = 0x9E3779B97F4A7C15. This is v0.8's `derive_round_key` with the message block set to 0.
- Mᵢ = Sᵘ·Tᵗ with u = (rkᵢ mod 4) + 1 and t = (⌊rkᵢ / 4⌋ mod 2¹⁶) + 1, as in v0.8. Here S = [[0, −1], [1, 0]], S⁴ = I, and Tᵗ = [[1, t], [0, 1]].
- sᵢ = (⌊rkᵢ / 2¹⁸⌋ mod 118) + 5, so 5 ≤ sᵢ ≤ 122.

| Round | rkᵢ (hex) | Mᵢ | sᵢ |
| --- | --- | --- | --- |
| 0 | 000058b90bfbea0f | [[1, 64132], [0, 1]] | 99 |
| 1 | 9e372406f2718d11 | [[−1, −25413], [0, −1]] | 35 |
| 2 | 3c6e4200e824d1e5 | [[−1, −13434], [0, −1]] | 46 |
| 3 | daa63f4b77249b0a | [[0, 1], [−1, −9923]] | 36 |
| 4 | 78dce40a285943ac | [[0, −1], [1, 20716]] | 47 |
| 5 | 171527f8c2aa1e8d | [[−1, −34724], [0, −1]] | 77 |
| 6 | b54c2a7a1b1c8803 | [[1, 8705], [0, 1]] | 42 |
| 7 | 5384e0b0bff9eb29 | [[−1, −31435], [0, −1]] | 65 |
| 8 | f1ba46fee5c75e47 | [[1, 55186], [0, 1]] | 60 |
| 9 | 8ff838bfdf4e1779 | [[−1, −34271], [0, −1]] | 58 |
| 10 | 2e7b7d751a49f309 | [[−1, −31939], [0, −1]] | 49 |
| 11 | ce657a8f8e85134d | [[−1, −17620], [0, −1]] | 92 |
| 12 | 66bb4b26effb662c | [[0, −1], [1, 55692]] | 99 |
| 13 | 08d176d27d33a71e | [[0, 1], [−1, −59848]] | 77 |
| 14 | a708f59b7b293822 | [[0, 1], [−1, −19977]] | 117 |
| 15 | 454090ac63ed6cf4 | [[0, −1], [1, 23358]] | 24 |

Negative entries mean p minus that number. Every key meets the conditions the Lean theorems need: det Mᵢ = 1, Mᵢ's top-right entry is nonzero, 2^sᵢ · 2^(127 − sᵢ) = 1, and both XOR steps undo themselves. No two rounds share a key.

**Where the round constants come from.** The 13 constants come from the author's Modular Time Field Theory research, which studied the Mandelbrot set and the Burning Ship map before turning to modular curves. They were chosen to connect the design to that work, in the hope that the hash's structure would give insight into it, and they carry no claimed cryptographic property. For k = 0 to 12,

```latex
\mathrm{RC}_k = c_k \oplus \bigl\lfloor 2^{48}\, w(k+2) \bigr\rfloor, \qquad w(n) = \sum_{d \mid n} \frac{\ln d}{d},
```

where cₖ is the coefficient of qᵏ in the modular invariant j(q) = q⁻¹ + 744 + 196884q + 21493760q² + …, so c₀ = 744, and w is the arithmetic weight from that research. v0.8's reference (`python/mtft/monster_hash_v08.py`) evaluates w in IEEE 754 double precision, adding ln(d)/d over the divisors d in increasing order. Recomputed with 60-digit arithmetic, 12 of the 13 values agree. For RC₄ the exact value is one less, because rounding in the double-precision sum lifts 2⁴⁸·w(6) just past an integer. So the values below are normative, and the formula records where they came from.

| k | RCₖ (hex) |
| --- | --- |
| 0 | 58b90bfbea0f |
| 1 | 5dbf8d3bf104 |
| 2 | b17216b029cf |
| 3 | 52670afbef35 |
| 4 | 102efd570b3f8 |
| 5 | 4767bede72e4 |
| 6 | f022e0a2607d |
| 7 | b4a2c4f08fba |
| 8 | 18b351f94beef |
| 9 | b7f3aa6d04bc4 |
| 10 | 51bc4be2a12bdb |
| 11 | 2074077f6b647aa |
| 12 | c22ff971886b6d0 |

v1.0 adds no round constants of its own. Each round already differs through its key, and the searches in `experiments/invariants` found no invariant subspace, polynomial invariant or symmetry crossing a round for such constants to break.

## The sponge

Hashing is pad, encode, absorb. The digest is read straight from the rate after the last permutation call.

```mermaid
flowchart LR
  IV["IV: rate 0, 0 · capacity tag, 32"] --> A1(("+ block 1"))
  A1 --> P1["P · 16 rounds"]
  P1 -. more blocks .-> A2(("+ last block"))
  A2 --> P2["P · 16 rounds"]
  P2 --> D["digest: a, b · 32 bytes"]
```

Blocks are added into the rate words a and b only. The capacity words c and d never meet the message and are never output.

1. **Initial value.** (a, b, c, d) = (0, 0, T, 32). T is the 15 ASCII bytes of `MonsterHash-1.0` read little-endian, 0x302e312d68736148726574736e6f4d. 32 is the digest length in bytes. A later mode with another tag or length gets unrelated outputs.
2. **Padding.** Append one byte 0x01, then zero bytes until the length is a multiple of 30.
3. **Encoding.** Each 30-byte block gives two words: bytes 0–14 and bytes 15–29, each read little-endian.
4. **Absorbing.** For each block (x, y): a ← a + x and b ← b + y, mod p. Then apply P.
5. **Digest.** After the last block, output a, then b, each as 16 bytes little-endian: 32 bytes.

The padding is sponge-compliant, proved in Lean: different messages give different block sequences, every message gives at least one block, and the last block is never zero. Since a and b are below 2¹²⁷, bits 127 and 255 of the digest are always 0. The digest carries 254 bits, matching the 254-bit capacity.

## Security

Generic attacks cost about 2¹²⁷. Differential and linear trails through the permutation are bounded by proofs. Algebraic attacks set the round count; the next section estimates them. A search for invariant subspaces and symmetries found none that crosses a round (`experiments/invariants`). Lean proves the Feistel steps of that picture (Theorem J). At every prime p ≡ 3 (mod 4) with p ≥ 7, one step keeps only four families of planes and the matching lines and hyperplanes, and two steps keep one plane and no line or hyperplane. Above 64, three steps keep nothing; above 256, four steps keep no line or hyperplane. Theorem K goes through a whole round, XOR included: at every prime p ≡ 3 (mod 4) above 256, so at 2¹²⁷ − 1, no round maps a hyperplane onto a hyperplane, and at 2¹²⁷ − 1 no round maps a plane onto a plane. No round maps a line onto a line either, at every prime p ≡ 3 (mod 4) above 1025, and that proof needs nothing about the XOR. Only planes through four Feistel steps on their own rest on the search.

**Generic bound.** Suppose P behaves like a random permutation. Then after N calls an attacker tells the sponge from a random oracle with advantage about N²/(2p²) ([Bertoni, Daemen, Peeters and Van Assche, EUROCRYPT 2008](https://www.iacr.org/archive/eurocrypt2008/49650180/49650180.pdf), with p² inner states in place of 2ᶜ). So collisions, preimages and second preimages of the 254-bit digest each cost about 2¹²⁷ calls. The paper works with bits and XOR; its argument carries over to words and addition mod p. This bound is cited, not proved in Lean.

**Proved in Lean at 2¹²⁷ − 1.**

| Property | Result | Lean |
| --- | --- | --- |
| Invertibility | every round, and P, is a bijection of (𝔽ₚ)⁴ | `key_valid`, `perm_injective`, `perm_surjective` |
| Fold, differences | maximum differential probability exactly 1/p = 2⁻¹²⁷ | `m127_fold_differential` |
| Fold, outputs | no output has more than 6 preimages | `m127_fold_preimages` |
| Two rounds | every trail has at most 1536 right pairs among p⁴ ≈ 2⁵⁰⁸ states, probability at most about 2⁻⁴⁹⁷ | `m127_two_round_bound` |
| Whole permutation | every trail has at most 1536 right pairs | `perm_trail_bound` |
| Linear trails | at least 2 active folds per round, so 32 over 16 rounds | `chain_active` |
| Invariant hyperplanes | no round maps a hyperplane onto a hyperplane, XOR included | `v10_round_no_hyperplane` |
| Invariant planes | no round maps a plane onto a plane, XOR included | `v10_round_no_plane` |
| Invariant lines | no round maps a line onto a line | `v10_round_no_line_all` |
| Padding | injective, and the last block is never zero | `decode_encode`, `encode_last_ne_zero` |

**What the sponge changes.** Every permutation call runs under the same 16 keys. So each bound covers every pair of inputs, in every pair of messages. An attacker who controls only the rate has p² ≈ 2²⁵⁴ inputs per call, and any one trail admits at most 1536 of them.

**One round is still cheap.** Theorem C's input difference lies in the rate words. So nothing rules out right pairs through the first round of a call, if the capacity holds the values Theorem C needs. Any trail through two rounds still has at most 1536 right pairs.

**Not proved.**

- **Differentials,** which sum over many trails. At small primes they are at random level from two rounds on. That is measured, not proved.
- **Algebraic attacks.** Trail bounds hold from two rounds on, so the 16 rounds are there for algebraic attacks. Each fold call depends on a sign, so a polynomial model must fix 80 sign bits per permutation call. Each round also has two bitwise XORs, which have no low-degree form over 𝔽ₚ. The Round count section estimates what they cost.
- **Side channels.** These depend on the implementation; see Porting to monstercore.

## Round count

Sixteen rounds stays. The cheapest known algebraic attack reaches the generic 2¹²⁷ level at 10 rounds, and would still need 15 if every fold sign came free.

**The attack.** A preimage means solving two equations in one block's two rate words, with the capacity fixed. Fix each fold's sign and count the XORs as additions, and a round becomes a polynomial map. The attacker guesses the signs, solves each fixed-sign system, and keeps a solution whose signs really match.

Its work is at least the number of sign patterns times D, the number of solutions of one system. Counting one field operation per solution, and treating the XORs as additions, both favour the attacker.

**What was measured.**

| Experiment | Result |
| --- | --- |
| E1: degree | Each round multiplies the degree by 32, or by 31 when its matrix swaps the rate words. After 16 rounds the rate words have degree about 2^78.7 and 2^77.7. The formula and an exact computer-algebra computation agree for 1–5 rounds at 2¹²⁷ − 1 and 2⁶¹ − 1. |
| E2: solutions | Each fold multiplies D by 4. D is a quarter of Bézout's bound (the product of the two degrees) at every stage measured, up to D = 16,384, with all solutions distinct. |
| E3: signs | Of the 80 fold signs per call, only round 1's first is fixed by the initial value. The other 79 show no bias or correlation over 131,072 calls. |
| E4: the attack | At the toy prime 8191 it broke one round with 16 sign patterns and 1,120 candidate solutions, where brute force tries 67 million inputs. It found exactly the preimage brute force found. |

**The estimate.** The generic attack costs 2¹²⁷ permutation calls, about 2^135.4 field operations. The attack's work, in log₂ field operations:

| Rounds | Signs guessed | Every sign free |
| --- | --- | --- |
| 9 | 128.8 | 84.8 |
| 10 | 143.8 | 94.8 |
| 14 | 203.6 | 134.6 |
| 15 | 218.5 | 144.5 |
| 16 | 233.5 | 154.5 |

Ten rounds reach the generic level, so 16 leave 6 rounds of margin. If all 79 signs came free, which E3 argues against, 15 rounds would still be needed.

**Limits.** This covers one attack family, measured at small sizes, with the XORs removed. Other algebraic methods and bit-level attacks are not covered. It is an estimate, not a proof; the scripts are in `experiments/round_count`.

## Test vectors

The Python reference (`reference/monsterhash_v10.py`) computes these vectors, and the Lean model reproduces every one. The kernel re-checks two of them: the permutation of the zero state and the empty-message digest. The messages cover the block boundaries: 29 bytes pad to one block, 30 and 31 bytes to two.

Digests, as hex bytes in output order:

```csv
message,bytes,digest
(empty),0,51d7d288795df9bd4649a3204ef7942165c8946538bdb68ceecdd84685dada42
abc,3,91493b8242248b5c9b0af6f9f97a6723c677105b64b340c3fba6be38f8f0ec51
MonsterHash,11,3b4c46e50b3e2c52896a4bfee0dc4d1be180062066ff3dbe04d2eb67681afd5d
bytes 00..1c,29,5fecb88c79bf2ecf7bdc6cc9d7702806d0ad683ceb6ba375c7e15b4d9e8ab675
bytes 00..1d,30,0a76762ca969489047c929f7f9266e01093a12d4843e8a835e75fe000e666c64
bytes 00..1e,31,5cd83d8dfa9769bf28a45f51a931d929f5002e7b7bb00b6d13e5f2fc393a3302
bytes 00..3b,60,e70c51c494c196ee52f983060538704318922a61ca1ad30d0e74c6385650fe43
The quick brown fox jumps over the lazy dog,43,addb1e09ee346837279cfc3adf06117706776158b672f67efe7f5631e45d3d51
byte i = i mod 251,1000,da221fa9a98d50d1fa37c6215e93343ca0066d6350a5ba559a5f43a6f786e377
```

The permutation alone, words as hex numbers:

```csv
input,a,b,c,d
zero state,7dbdd8a4cee9d9b3e0d6004b0de3b15b,01c318581687fe2e680ee347748900a0,770687ab67ececa5b89722a8ef5db9ce,7aa076feae60fbf58d927448c1478110
IV,7b87a510f83a07c65323c6b1dbb63a7b,42ab191d261ba8653d1d1000769bb206,644ecc9e9958cf3f4784c380676cd748,5e23d281a6fe98a38828d3eb79d7f59e
```

`reference/kat_v10.json` holds the same vectors with the round keys and matrices.

## The Lean model

`V10.lean` defines everything in this spec and proves the properties below; `KAT10.lean` checks the vectors. A clean build of the whole project takes a minute or two. The 232 audited theorems rest only on Lean's three standard axioms, with no `sorry` and no `native_decide`.

| | Statement | Lean name |
| --- | --- | --- |
| V1 | The round keys are v0.8's `derive_round_key` with the message block set to 0, and every one is valid | `rk_eq_derive`, `key_valid` |
| V2 | Each round computed with bit rotations equals the general round at its key, and P is a bijection | `roundBits_eq`, `perm_injective`, `perm_surjective` |
| V3 | Decoding recovers every byte string, every message gives at least one block, and the last block is never zero | `decode_encode`, `encode_injective`, `encode_ne_nil`, `encode_last_ne_zero` |
| V4 | Every trail through P has at most 1536 right pairs | `perm_trail_bound` |
| V5 | The model reproduces the reference's 11 vectors, 2 of them inside the kernel | `KAT.kat_perm_zero`, `KAT.kat_empty` |

Since every key is valid, Theorems A–I at 2¹²⁷ − 1 (`Instances.lean`) apply to every round of P. Theorem J, on Feistel steps, needs no key and holds at 2¹²⁷ − 1 through `Instances.modulus127`. Theorem K covers every round of P through `v10_round_no_hyperplane`, `v10_round_no_plane` and `v10_round_no_line_all`. The model follows the Python reference line by line, and the vectors confirm the match: change one hex digit of a vector and the build fails.

## Porting to monstercore

A port is correct when it reproduces every vector in `reference/kat_v10.json`. The Python reference is the executable form of this spec.

1. **Field arithmetic.** Keep each word in a 128-bit integer (`u128` in Rust), below p. Multiply with four 64-bit products into 256 bits. Write the product as h·2¹²⁷ + l and add h + l, since 2¹²⁷ ≡ 1 (mod p); one conditional subtraction of p finishes the reduction. A permutation call needs 240 full multiplications (3 per fold call, 5 fold calls per round, 16 rounds) and 96 by small constants.
2. **Constant time.** |x − m| and the XOR repair's edge case branch on data. Write both with masks, not branches, so that hashing secrets such as keys or passwords leaks nothing through timing. The round keys are public, so they can stay in tables.
3. **Round keys.** Store the 16 matrices and rotation amounts from the Round keys table. Each matrix has one entry ±t and three entries 0 or ±1, so the SL(2) step needs two multiplications by t.
4. **Rotations.** Rotate the 127-bit value, or multiply by 2ˢ mod p. The two agree (`roundBits_eq`).
5. **Encoding.** Read 15 bytes little-endian into a word. Write the digest as a then b, 16 bytes each, little-endian.
6. **Tests.** Port `kat_v10.json` as unit tests, together with the inverse-permutation round trip from the Python self-test.
7. **Migration.** v1.0 digests differ from v0.8's on every input. Keep v0.8 under its own name for anything that stored its digests, and plan the switch product by product.
