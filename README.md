# MonsterHash in Lean 4

Machine-checked proofs about MonsterHash, a hash function built on arithmetic modulo the Mersenne primes 2¹²⁷ − 1 and 2⁵²¹ − 1.

MonsterHash is a sponge hash, the same overall design as SHA-3. Its permutation works on four numbers modulo a prime p:

- **MonsterHash v1.0** uses p = 2¹²⁷ − 1, 16 rounds and a 32-byte digest.
- **MonsterHash-521** uses p = 2⁵²¹ − 1, 29 rounds and a 64-byte digest, or 32 bytes as an option.

The code you would run (the Python reference, the Rust library and its C interface) lives in the main repository, [monsterhash](https://github.com/Kaizoku-Ronin/monsterhash). This repository holds the proofs: about 17,500 lines of Lean 4 in 47 files.

Each property of the hash is stated as a theorem, and Lean's kernel checks every proof. If `lake build` succeeds on your machine, every theorem here is proved, resting only on Lean's kernel and three standard axioms. You don't need to read the proofs to trust them; you need to read the statements, and the section [How to read a theorem](#how-to-read-a-theorem) shows how.

The theorems prove a lot about the hash's structure. They don't prove that MonsterHash is secure: no one knows how to prove that for any hash function, SHA-2 and SHA-3 included. [What is not proved](#what-is-not-proved) says exactly where the proofs stop.

## What is proved

The letters in brackets point to [THEOREMS.md](THEOREMS.md), which lists every theorem with its Lean names.

- **Nothing is lost.** Every round, and the whole permutation, is a bijection: different inputs always give different outputs. (A4, V2, T2)
- **A bug was found and fixed.** In version 0.8 the round's XOR step, as shipped, merged inputs; the kernel checks two states that collide. The repaired XOR undoes itself, so it loses nothing. (A1, A2, A5)
- **The fold spreads differences.** The fold is the round's nonlinear function. A given input difference leads to a given output difference for at most a 1/p fraction of inputs, and outside one special family of differences, for at most 6 inputs. (B)
- **The fold is close to uniform.** No output of the fold has more than 6 inputs. (H)
- **One round has a shortcut; two rounds don't.** A single round has a differential that 2p explicit inputs follow (C). From two rounds on, any single differential trail is followed by at most 1536 of the p⁴ possible inputs. That is a probability of about 2⁻⁴⁹⁷ for v1.0 and 2⁻²⁰⁷³ for MonsterHash-521. (C to G, V4, T4)
- **Linear trails stay active.** Every linear trail with a nonzero mask activates at least 2 folds per round. (I)
- **No subspace survives a round.** No round maps a line, a plane or a hyperplane of states onto one of the same kind, which rules out invariant-subspace attacks in those dimensions. Three Feistel steps alone already keep none. (J, K, T4)
- **The padding is safe.** Different messages give different sequences of blocks, as a sponge needs. The modes, and the two MonsterHash-521 digest lengths, start from different states. (V3, V6, V7, T3)
- **The primes are prime.** 2⁶¹ − 1, 2¹²⁷ − 1 and 2⁵²¹ − 1, by certificates that the kernel checks. (P1, P3; 2⁶¹ − 1 in `M61.lean`)
- **The Lean model is the real hash.** It reproduces the reference implementations' test vectors, and changing one hex digit makes the build fail. (V5, V8, T5)

## What is not proved

- **Differentials.** The bound of 1536 covers each trail on its own. A differential sums over every trail with the same input and output difference, and that sum is not bounded here.
- **Algebraic attacks.** The round counts, 16 and 29, come from experiments and a cost model in [`experiments/round_count`](experiments/round_count), not from proofs.
- **Linear attacks in general.** The proofs count active folds, but they bound a fold's correlation only for masks on its first output word (I1).
- **Some subspaces.** Planes through exactly four Feistel steps, and sets that become subspaces only after several rounds, were searched for, not proved absent.
- **The sponge's generic security.** It follows from a published theorem (Bertoni, Daemen, Peeters and Van Assche, 2008) that is cited, not re-proved here.
- **Implementations.** Side channels, such as timing, are outside the model.

[THEOREMS.md](THEOREMS.md#limits-in-detail) gives the full list of limits.

## Check it yourself

```sh
curl https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -sSf | sh
git clone https://github.com/Kaizoku-Ronin/monsterhash-LEAN
cd monsterhash-LEAN
lake build
```

elan, Lean's version manager, reads `lean-toolchain` and installs Lean 4.36.0. Nothing else is downloaded: there is no Mathlib dependency. A clean build took about 3 minutes on one machine, and it ends with `Build completed successfully`.

On the way, `Audit.lean` prints the axioms behind each of 232 headline theorems, one line each:

```
info: MonsterHash/Audit.lean:32:0: 'MonsterHash.Round.round_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Every line lists at most these three: `propext`, `Classical.choice` and `Quot.sound`, Lean's standard axioms, which Mathlib rests on too. An unfinished proof would show up as `sorryAx` in its line; none does. The code has no `sorry`, no `native_decide` and no new `axiom`.

## How to read a theorem

A Lean theorem has a name, its inputs and hypotheses in brackets, and its conclusion after the colon. The proof comes after `:=`. The kernel checks the proof, so you can skip it and read the statement.

**Example 1: the permutation is a bijection** (`MonsterHash/V10.lean`)

```lean
theorem perm_injective {s t : St P127} (h : perm s = perm t) : s = t
```

Take any two states `s` and `t`. If the v1.0 permutation `perm` gives the same output for both (the hypothesis `h`), then `s = t`. In other words, the permutation never merges two inputs.

- `St P127` is a state: four numbers a, b, c, d modulo `P127` = 2¹²⁷ − 1 (`Round.lean`, `M127.lean`).
- Curly brackets `{…}` hold inputs that Lean works out for itself; round brackets `(…)` hold inputs and hypotheses that are given.

**Example 2: the trail bound** (`MonsterHash/V10.lean`)

```lean
theorem perm_trail_bound (Δ : St P127) (hΔ : Δ ≠ ⟨0, 0, 0, 0⟩) (τ : Nat → Trail P127)
    (e : Nat → Fin P127 × Fin P127) : AtMost (PermTrail Δ τ e) 1536
```

Take any nonzero input difference `Δ`, and any choice of the differences inside each round (`τ` and `e`). Then at most 1536 states follow that trail through the whole permutation.

- `AtMost P n` (`RightPairs.lean`) means that every list of distinct values with property `P` has length at most n. So "at most 1536 right pairs" means, literally, that no list of 1537 distinct right pairs exists.

**Example 3: the repaired XOR** (`MonsterHash/XorRepair.lean`)

```lean
theorem xorRepair_involutive {k X b : Nat} (_hX : X < 2 ^ k) (hb : b < 2 ^ k - 1) :
    xorRepair (2 ^ k - 1) X (xorRepair (2 ^ k - 1) X b) = b
```

For any word size k, any mask X and any value b below 2ᵏ − 1, applying the repaired XOR twice gives b back. So the step undoes itself, and it is a bijection.

**Naming conventions.**

- The general theorems work for any modulus `p` with the hypothesis `Modulus p`, which every prime p ≡ 3 (mod 4) with p ≥ 7 satisfies (`modulus_of_prime`). They also work for any round key `K : Key p` that satisfies `Key.Lin K` or `Key.Valid K` (`Round.lean`; [THEOREMS.md](THEOREMS.md#round-keys) explains both).
- Results at a specific prime start with `v08_`, `m127_` or `m521_` (`Instances.lean`, `Tier521.lean`). The hash models live in the namespaces `V08`, `V10`, `V10.Modes` and `V521`.
- Every headline theorem has a line in `Audit.lean`, so that file doubles as a checklist of what is proved.

## How the Lean connects to the real hash

1. `Round.lean` defines one round for any modulus, with the round key as a parameter.
2. `V10.lean` and `V521.lean` define each version the way an implementation computes it, with bit rotations and bitwise XORs. For each round, `roundBits_eq` proves that this equals the general round at that round's key, so the general theorems apply to the hash as specified.
3. `reference/` holds Python reference implementations written from the specifications. `KAT10.lean`, `KAT521.lean` and `KATModes.lean` check the Lean models against their test vectors at build time, a few of them inside the kernel.
4. The Rust library in the main repository is tested against the same vectors.

## What you have to trust

- **Lean's kernel and its three standard axioms.** `lake build` prints the axioms behind every headline theorem.
- **That the Lean definitions say what the specifications say.** The models follow the Python references line by line, and the test vectors confirm the match.
- **Two results that are cited or measured, not proved here:** the sponge's generic security theorem, and the round-count experiments.

## Map of the repository

**Foundations**

- `Basic.lean`: primes, Euclid's lemma and arithmetic modulo p
- `Fermat.lean`: Fermat's little theorem; primes p ≡ 3 (mod 4) satisfy the fold's hypotheses
- `Poly.lean`, `PolyAlg.lean`: polynomials over 𝔽ₚ, with root bounds and exact degrees
- `M61.lean`, `M127.lean`, `M521.lean`: the primality certificates for 2⁶¹ − 1, 2¹²⁷ − 1 and 2⁵²¹ − 1

**The hash**

- `Fold.lean`: the fold and its differential bound (B)
- `XorRepair.lean`: the shipped and the repaired XOR (A1, A2)
- `Round.lean`: one round for any modulus, round keys and the inverse round (A4)
- `V08.lean`, `Hash.lean`, `KAT.lean`: version 0.8 as shipped, its digest and its test vectors
- `V10.lean`, `KAT10.lean`: MonsterHash v1.0
- `V10Modes.lean`, `KATModes.lean`: v1.0's XOF, MAC, KDF, keystream and authenticated encryption
- `V521.lean`, `KAT521.lean`: MonsterHash-521
- `Instances.lean`, `Tier521.lean`: the general theorems applied at each prime

**Differential trails (C to H)**

- `Shortcut.lean` (C), `TwoRounds.lean` (D), `RightPairs.lean` (E), `CrossMix.lean` (F)
- `Know.lean`, `Rules.lean`, `Rules2.lean`, `ThroughXM.lean`, `Certs.lean`, `TheoremG.lean` (G). `Certs.lean` and the case tree in `TheoremG.lean` are written by the scripts in `scripts/`, and the kernel checks what they wrote.
- `Preimage.lean` (H)

**Linear trails (I)**

- `LinearFold.lean`, `LinearTrails.lean`

**Invariant subspaces (J, K)**

- `Shape.lean`, `ShapeSteps.lean`, `ShapeTwo.lean`, `ShapeExact.lean`, `ShapeThree.lean`, `ShapeThreeSteps.lean`: lines, planes and hyperplanes through Feistel steps alone (J)
- `ShapeRound.lean`, `ShapePlane.lean`, `ShapeLine.lean`, `ShapeLineSpecial.lean`, `ShapeLineFixed.lean`: the same through whole rounds (K)

**The audit**

- `Audit.lean`: prints the axioms behind each headline theorem

**Outside the Lean**

- `SPEC-v1.0.md`, `SPEC-v1.0-521.md`: the specifications of v1.0 and MonsterHash-521
- `THEOREMS.md`: every theorem with its Lean names, and the limits in detail
- `reference/`: the Python reference implementations, their test vectors, and the scripts that write the KAT files
- `experiments/`: the searches and measurements behind the round counts and the limits; each folder has its own README
- `scripts/`: the generators for Theorem G's certificates

## Glossary

- **𝔽ₚ**: the integers modulo a prime p. In the Lean code, `Fin p`.
- **Mersenne prime**: a prime of the form 2ⁿ − 1. Reducing modulo such a prime is cheap, and rotating bits is the same as multiplying by a power of 2.
- **Sponge**: a hash that adds message blocks into one part of its state (the rate), keeps the other part hidden (the capacity), and applies a fixed permutation between blocks.
- **Round**: the repeated building block of the permutation: an SL(2) matrix step, four Feistel steps, a cross-mix and a rotation.
- **Fold**: the round's nonlinear function, F(x, y) = (|x − m|² − |y − m|² + x, 2·|x − m|·|y − m| + y) with m = (p − 1)/2. It is the Burning Ship fractal's map carried over to 𝔽ₚ.
- **Feistel step**: (a, b, c, d) ↦ (c, d, a + F₁(c, d), b + F₂(c, d)), where F₁ and F₂ are the fold's two outputs.
- **Differential trail**: a fixed difference at every step between two inputs. A **right pair** is a pair of inputs that follows it. A **differential** fixes only the first and the last difference.
- **Linear trail**: a fixed mask at every step. A fold is **active** when its mask is nonzero.
- **Line, plane, hyperplane**: flat sets of states of dimension 1, 2 and 3 inside the four-dimensional space 𝔽ₚ⁴.
- **Kernel**: the small core of Lean that checks every proof.
- **Axiom**: an assumption that a proof rests on. `#print axioms` lists them.
- **sorry**: Lean's placeholder for a missing proof.

## Adding theorems

New results are welcome, above all on the open problems: differentials, algebraic degree and solution counts, and planes through four Feistel steps.

- Use Lean's core library only, so that the build stays small and quick to check.
- No `sorry`, no `native_decide` and no new `axiom`.
- State results for a general modulus and key where you can, then apply them at each prime in `Instances.lean` or `Tier521.lean`.
- Add a `#print axioms` line to `Audit.lean` for each headline theorem, and a row to `THEOREMS.md`.

## Regenerating the generated files

`scripts/` holds the Python that wrote `Certs.lean` and the case tree in `TheoremG.lean`. Lean checks their output, so the scripts need not be trusted.

```sh
cd scripts
python3 pat2.py      # 211 feasible trail shapes through the cross-mix
python3 finder3.py   # a derivation for each, in terms of the Lean steps
python3 gen.py       # writes ../MonsterHash/Certs.lean
python3 tree.py      # the case tree
python3 gentree.py   # writes ../MonsterHash/TheoremG.lean (case tree part)
python3 coeffs.py    # derives and checks the polynomial coefficients (needs sympy)
```

`gentree.py` rewrites all of `TheoremG.lean`, the two-round section included. In the case tree, contradictory type combinations are closed by linear algebra on the differences. When p is a variable, the ring solver cannot divide by 2 or 3, so the generator supplies 2x ≠ 0 and 3x ≠ 0 for the nonzero coordinates of the mirror lines. Four of the 96 contradictions need this.

The test vectors come from the references:

```sh
cd reference
python3 monsterhash_v10.py > kat_v10.json   # runs the self-tests first
python3 gen_kat10.py                         # rewrites ../MonsterHash/KAT10.lean
python3 monsterhash_521.py > kat_521.json
python3 gen_kat521.py                        # rewrites ../MonsterHash/KAT521.lean
```

Changing a parameter, such as the round count, means changing it in both the reference and the Lean model, then regenerating. The proofs need only two rounds or more.

## How this was made

Much of this development was written with AI assistance (Anthropic's Claude), under the author's direction. That does not change what you have to trust: the kernel checks every proof, and the statements are here to read.

## License

Apache-2.0; see [`LICENSE`](LICENSE). © 2026 Roger Tano, MTFT Research Program. The reference implementations and test vectors also ship in the main [monsterhash](https://github.com/Kaizoku-Ronin/monsterhash) repository, under MIT.
