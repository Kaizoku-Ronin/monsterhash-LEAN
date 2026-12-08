# Invariant subspaces and hidden symmetries

**Question.** Does v1.0's permutation, or any of its rounds, preserve structure an attacker could follow? Four kinds of structure are searched:
- an affine subspace mapped onto an affine subspace (invariant subspace attacks; Leander, Abdelraheem, AlKhzaimi and Zenner, CRYPTO 2011);
- a polynomial invariant (nonlinear invariant attacks; Todo, Leander and Sasaki, ASIACRYPT 2016);
- a symmetry: a simple map φ with R ∘ φ = ψ ∘ R for an affine ψ;
- a partition of the state that rounds respect.

Additive round constants exist mainly to break such structure (Beierle, Canteaut, Leander and Rotella, CRYPTO 2017). So the answer decides whether v1.0 needs them.

**Answer: no.** Structure survives at most two of the four Feistel steps in a round, and nothing survives a round. v1.0 keeps its round keys and adds no constants.

| | Search | Where | Result |
|---|---|---|---|
| S1 | Affine subspaces of dimension 1, 2, 3 through 1–4 Feistel steps | exhaustive at p = 7 and p = 31 | 1 step: exactly the counts the analysis below predicts. 2 steps: exactly one plane. 3 or 4 steps: none. |
| S2 | The same through each round and through the permutation | exhaustive at p = 7 (all 16 rounds) and p = 31 (rounds 0, 1, 3 and 4, one for each of the four kinds of SL(2) matrix) | none in any dimension, for every round searched and for the permutation |
| S3 | Polynomial invariants g(R(x)) = g(x) + c, and relations g(R(x)) = h(x) | 2¹²⁷ − 1, exact linear algebra | none of degree ≤ 4 for any round or the permutation; none of degree ≤ 6 for round 0 or the permutation |
| S4 | Symmetries R ∘ φ = ψ ∘ R with ψ affine, over 2,069 structured maps φ | 2¹²⁷ − 1 | one Feistel step: 11, the fold's mirror and swap symmetries. Two or more steps, every round, the permutation: none. |
| S5 | Half-patterns: which side of m each word lies on | 2¹²⁷ − 1, 4,096 states per map | one step: strongly dependent (z = +580). Two steps on: independent (all \|z\| < 3; the two largest, rechecked at 32,768 states, fall to \|z\| < 0.3). |

At p = 31 a search covers about 9.2 × 10⁸ cosets per dimension: every line, every plane and every hyperplane of 𝔽ₚ⁴.

## The shape

Write the fold as F(z) = z + G(z). With X = x − m and Y = y − m, G = (X² − Y², 2|X||Y|). A Feistel step is (L, R) ↦ (R, L + R + G(R)). It maps an affine subspace onto one only if G is affine on the part of R the subspace lets vary, modulo the directions in which it lets L vary. Two facts decide where that happens:
- **G₁ = X² − Y² never sees a sign.** It is affine along exactly two directions, (1, 1) and (1, −1).
- **G₂ = 2|X||Y| depends on the signs.** Along a line it is affine only where it vanishes, on the axes X = 0 and Y = 0.

**One step** therefore maps onto affine subspaces exactly:
- (p + 1)p³ lines, those whose right half R is fixed;
- 2p³ + 3p² planes:
  - p² with R fixed;
  - 2p³ with R on a line of direction (1, ±1) and L moving along b;
  - 2p² with R on an axis through the centre, c = m or d = m, and L moving along a;
- (p + 1)p hyperplanes, those defined by R alone.

The search finds exactly these numbers at both primes. At p = 31 they are 953,312, 62,465 and 992, out of about 9.2 × 10⁸, 9.2 × 10⁸ and 954,304.

**Two steps** keep exactly one plane at both primes:

  {b = 0, d = m} ↦ {b = m, d = p − 1}

Both folds read y = m, where G₂ = 0 and F₂(x, m) = m. This is the horizontal mirror line of Theorems E–G.

**Three steps** keep nothing in the search, and neither do four steps or a whole round.

**Proved.** Theorem J of the Lean project proves the one- and two-step results for every modulus satisfying `Modulus`: every prime p ≡ 3 (mod 4) with p ≥ 7, 2¹²⁷ − 1 included. It proves the three-step result at every such prime above 64. For four steps it proves that no line or hyperplane survives, at every such prime above 256.
- One step: `Shape.line_one_step` and `Shape.line_one_step_of`, `Shape.plane_one_step_iff`, `Shape.hyperplane_one_step` and `Shape.hyperplane_one_step_of`.
- Two steps: `Shape.two_steps_plane_iff` (the one plane), `Shape.two_steps_no_line`, `Shape.two_steps_no_hyperplane`.
- Three steps: `Shape.three_steps_no_line`, `Shape.three_steps_no_plane`, `Shape.three_steps_no_hyperplane`.
- Four steps: `Shape.four_steps_no_line`, `Shape.four_steps_no_hyperplane`.

The Lean states the families; `count_families.py` counts the plane families as Lean defines them (`OneStep`): 833 at p = 7, and 2p³ + 3p² at p = 11 and p = 13.

The other searches show the same shape.
- **Polynomial relations.** Degree-2 relations through 1, 2, 3, 4 steps number 6, 2, 1, 0. All of them come from the sign-free G₁.
- **Symmetries.** The fold's symmetries are its mirrors, x ↦ −1 − x on c or d, and the swap of c and d. The swap flips the sign of G₁, which a sign change on a absorbs. Together they give the 11 symmetries of one step, and none of them survives a second step.
- **Half-patterns.** The half-pattern passes through one step, since L′ = R, and is gone after two.

## Limits

- S1 and S2 are exhaustive only at toy primes. The toy round keeps every ingredient but takes constants mod p: at p = 31 the mask 744·d is 0, and at p = 7 the mask 168·b′ is 0. The one- and two-step results are now proved at every such prime (Theorem J). Theorem K proves the whole round in every dimension: no hyperplane survives it at any such prime above 256, no plane at 2¹²⁷ − 1, and no line at any such prime above 1025. Theorem J proves that nothing survives exactly three Feistel steps at any such prime above 64, and that no line or hyperplane survives four above 256. That no plane survives exactly four Feistel steps, without the cross-mix, is still only searched, at p = 7 and p = 31. `experiments/round_xor` adds checks at p = 127, where both masks are nonzero.
- S3 stops at degree 4, or 6 for round 0 and the permutation.
- S4 tries a structured family of maps, not every affine map.
- Not searched: bit-level (𝔽₂) invariants of the XOR and rotation steps, and invariant sets of other shapes.

## Files and how to run

| File | Contents |
|---|---|
| `model.py` | v1.0's round at any modulus 2ᵂ − 1; at W = 127 it reproduces `reference/kat_v10.json`. Builds the toy tables. |
| `affine_search.c` | S1 and S2: every affine subspace of dimension 1–3, every coset |
| `poly_invariants.py` | S3, with calibrations: it finds the linear layer's invariants and the Feistel steps' relations |
| `symmetries.py` | S4 and S5 |
| `count_families.py` | counts the planes in Theorem J2's four families, as `ShapeSteps.lean` defines them |
| `s1_p7.out`, `s1_p31.out`, `s3_poly.out`, `s4_s5.out`, `s5_recheck.out`, `count_families.out` | outputs |

```sh
python3 model.py tables /tmp/tables            # checks the model, writes p7_*.bin and p31_*.bin
gcc -O3 -fopenmp -o affine_search affine_search.c
./affine_search 7 /tmp/tables/p7_*.bin          # under a second
./affine_search 31 /tmp/tables/p31_F1.bin       # about 3 minutes per map on 2 cores
python3 poly_invariants.py                       # seconds; needs python-flint
python3 symmetries.py                            # seconds; needs python-flint
python3 count_families.py 7 11 13                # about 9 minutes
```
