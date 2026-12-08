# The whole round, through the XOR

**Question.** Can a whole round of v1.0 map an affine subspace (a line, plane or hyperplane of 𝔽ₚ⁴) onto another one, once its two bitwise XORs are taken into account? `experiments/invariants` searched this at p = 7 and p = 31. The XOR is not an 𝔽ₚ-operation, so no algebraic proof covered it.

**Answer: no, in every dimension.**
- **Hyperplanes: proved.** Theorem K proves that no round maps a hyperplane onto a hyperplane, at every prime p ≡ 3 (mod 4) above 256, so at 2¹²⁷ − 1 (`ShapeRound.lean`).
- **Planes: proved.** No round maps a plane onto a plane, at 2¹²⁷ − 1 and at every prime p ≡ 3 (mod 4) above 2³⁰ whose exceptional lines (below) lie in no plane (`ShapePlane.lean`).
- **Lines: proved.** No round maps a line onto a line, at every prime p ≡ 3 (mod 4) above 1025. `ShapeLine.lean` covers the generic directions, `ShapeLineSpecial.lean` the lines along which (c, d) moves after the SL(2) step, and `ShapeLineFixed.lean` the lines with (c, d) fixed. The searches agree: no special line maps onto a line at p = 31 or p = 47.

## The reduction: where the XOR drops out

The SL(2) step and the rotation are linear, so only T = cross-mix ∘ four Feistel steps matters. Write y = (a, b, c, d) for the state after the Feistel steps. The cross-mix's a′ and c′ use only + and × (and the fold). Its b′ and d′ depend only on (b, d), through the two XOR steps.

On two hyperplanes of the output, the inverse cross-mix needs no XOR at all:

| Slice | Inverse cross-mix | XOR facts used |
|---|---|---|
| H₂ = {d′ = 168·b′} | (b, d) = (b′, 0) | x ⊕ x = 0, x ⊕ 0 = x |
| H₁ = {b′ = 0} | (b, d) = (744·d′, d′) | x ⊕ 0 = x, 0 ⊕ X = X |

The repaired XOR has these facts at every Mersenne prime (`Shape.slices_key127` at 2¹²⁷ − 1). So if T mapped V onto W, four inverse Feistel steps would map the slice W ∩ H₂ (or W ∩ H₁) into V. That statement contains no XOR.

## Hyperplanes (Theorem K)

Suppose W is a hyperplane. Then W ∩ H₂ or W ∩ H₁ contains a line along which b and d stay fixed, and either a moves or only c moves with b = d = 0. Four inverse Feistel steps would map that line into the hyperplane V.

Along such a line, fix each fold's sign: the four coordinates of the result are then polynomials in the line's parameter. Their exact degrees are distinct, so no nonzero functional of them is constant:

| Line | Degrees of (x.a, x.b, x.c, x.d) |
|---|---|
| a moves, b ≠ m | (16, 15, 8, 7) |
| a moves, b = m, d ≠ −1 | (16, 14, 8, 6) |
| a moves, b = m, d = −1 | (16, 12, 8, 4) |
| only c moves, b = d = 0 | (8, 7, 4, 3) or (8, 6, 4, 2) |

Each functional is then a nonzero polynomial of degree at most 16 for each of the 16 sign patterns, so it is constant at no more than 256 points. That rules out p > 256.

`degrees.py` recomputes the table with exact polynomials at 2¹²⁷ − 1, for all 16 sign patterns.

## Planes (Theorem K)

Suppose W is a plane. Then W ∩ H₂ or W ∩ H₁ contains a line, or W fixes (b′, d′). Each case gives a line that four inverse Feistel steps, after the inverse cross-mix, would map into the plane V:

| Line | After the inverse cross-mix | Degrees of (x.a, x.b, x.c, x.d) |
|---|---|---|
| in H₂, b′ moves | a, b, c, d of degrees 2, 1, ≤ 1, 0 | (32, 31, 16, 15) |
| in H₁, d′ moves | a, b, c, d of degrees 2, 1, ≤ 2, 1 | (32, 31, 16, 15) |
| in H₂ or H₁, b′ and d′ fixed | b and d fixed; a moves, or only c moves | as for hyperplanes, except on the exceptional lines |
| W fixes (b′, d′) | a line along which a moves | as for hyperplanes |

On the first two kinds the cross-mix's own fold adds a fifth sign, so a functional is a nonzero polynomial of degree at most 32 for each of 32 sign patterns, and is constant at no more than 1024 points. On H₁, a's top coefficient is κ·Ud² with κ = 2·196883·744·σ − 744² + 1, which is 292408369 or −293515439; both are below 2³⁰, so for p > 2³⁰ it is not 0.

**The exceptional lines.** Along a line with b and d fixed on which only c moves, the degrees are (8, 7, 4, 3) or (8, 6, 4, 2), except when b = −1 and the second inverse step folds at the centre m. Then the image lies in the hyperplane d = 0, split by one fold's sign into two planes. So these lines do not affect hyperplanes, but for planes both signs must occur along them. At 2¹²⁷ − 1 only two such lines come out of the slices, both from H₂: (a₀, −1, ·, 0) with a₀ ∈ {1, −2}. (One from H₁ would need d·744 = −1 and |a − m| = m − 1 − d mod p, which exceeds m there.) The kernel computes four image points on each and the 3 × 3 determinant of their differences, 25183978158 and 105080602; neither is 0, so neither image lies in a plane (`excOK_127`). At p = 31 and p = 127 the search found exactly these two.

`core_no_plane` assembles the cases and `round_no_plane` adds the rotation and the SL(2) step.

## Lines (Theorem K, generic directions)

If a round mapped a line onto a line W, some nonzero combination of a′ and c′ alone would be constant on W. The cross-mix's a′ and c′ need no XOR, so this is claim L1:

| Claim | Status |
|---|---|
| L1: on no line is a nonzero combination of a′ and c′ constant | proved for every line, p > 1025; p = 31: none among all 917,086,144 lines |

Here the line runs forward from the SL(2) step. Fix each fold's sign: R − m is then a polynomial in the line's parameter with coefficients in 𝔽ₚ[i] = 𝔽ₚ². Each Feistel step squares it, conjugating when the sign is −1, and adds terms of lower degree. Write ζ for the line's (c, d)-direction and η for its (a, b)-direction:

| Line | R₃ − m | R₄ − m | Degrees of (a′, c′ − 143·a′) |
|---|---|---|---|
| ζ¹⁶ ∉ 𝔽ₚ | degree 8, top ζ⁸ | degree 16, top ζ¹⁶ | (32, 24) |
| ζ = 0, η⁸ ∉ 𝔽ₚ | degree 4, top η⁴ | degree 8, top η⁸ | (16, 12) |

The tops are up to conjugation. a′'s top coefficient is −(Im of R₄'s top)², and c′ − 143·a′'s is 2σ·(Im of R₃'s top)·(Im of R₄'s top). Both are nonzero exactly when ζ¹⁶ ∉ 𝔽ₚ (resp. η⁸ ∉ 𝔽ₚ). With two different degrees, no nonzero combination is constant: 32 sign patterns, each a polynomial of degree at most 32, so p > 1024 suffices.

## The special directions (Theorem K, proved)

The special directions are those with ζ¹⁶ ∈ 𝔽ₚ (16 slopes at 2¹²⁷ − 1, since 16 divides p + 1), or ζ = 0 and η⁸ ∈ 𝔽ₚ (8 slopes). There the top coefficient of R₄ − m is real, the degree-32 term of a′ cancels, and each further condition on the line lowers Im(R₄ − m) by one degree. `lines.py` shows the cascade at 2¹²⁷ − 1:

| Special line | Degrees of (a′, c′ − 143·a′) | Independent? |
|---|---|---|
| ζ¹⁶ ∈ 𝔽ₚ, random offset | (30, 22) or (30, 23) | yes |
| ζ = 0, η⁸ ∈ 𝔽ₚ, random offset | (14, 10) or (14, 11) | yes |
| one more linear condition | (28, 20) or (28, 22) | yes |
| deepest horizontal family: d fixed at 0, b = m − σ(c − m) | (16, 16); a′ − 196882·(c′ − 143·a′) has degree 4 or 8 | yes |
| (c, d) fixed, η real, R₁ − (m, m) real at t = 0 | (12, 8) | yes |
| the same with d = 0, so that Y is constant | (8, 8) | yes |

Every sample stays independent, and `special_lines.c` finds no failure among all special lines at p = 31 and p = 47.

**The proof.** Write X + iY = R₃ − m and U + iW = R₂ − m. Once the top coefficient is real or imaginary, R − m is dominated by one part. a′ and c′ − 143·a′ are explicit polynomials in X, Y, U and W. a′ has exact degree 2(deg X + deg Y) once deg X + deg Y exceeds the degree of R₃ − m, and c′ − 143·a′ usually has lower degree. Lean settles all 24 slopes this way:
- **15 of the 16 special (c, d)-slopes.** If X or Y had degree at most 4, every value of R₂ − m would lie on one line of direction ω ∈ {1, i, 1 ± i}. The coefficients of R₂ − m then force ζ ∥ ω and ζ⁴ ∥ ω. ζ ∥ ω makes ζ⁴ real, so ω = 1 and ζ would be real. Every slope except the horizontal one (d fixed) therefore separates for all 32 sign patterns (`para_chain`, `para_zeta`, `xy_big`, `ag_exact_var`).
- **The horizontal slope.** The degrees can tie only when Im(R₁ − m) ≡ 0 with d ≠ m along the line. That needs one particular value of the first fold's sign, sgn(c)·sgn(d), which takes each value on about half the line. The other half lies in patterns that separate: a product of 16 polynomials of degree at most 32, so at most 512 points, too few for p > 1025 (`half_count`, `line_core_horiz`).
- **The 8 slopes with (c, d) fixed.** Here Q₁ = R₁ − m has degree 1 with top η, X = Re Q₁ + m + U + U² − W² and Y = Im Q₁ + m + W + 2σ₃·U·W.
  - If η⁴ ∉ 𝔽ₚ, Y has degree 4 and X is not constant. If U + U² − W² had degree at most 1, its t² and t coefficients would vanish together, leaving X = Re Q₁ + const, of degree 1. The degrees separate (`alg_x`).
  - If η⁴ ∈ 𝔽ₚ, X has degree 4 and Y at most 3. With deg Y = 3 the degrees separate. With deg Y = 1 or 2, a′ has degree 8 + 2·deg Y, and c′ − 143·a′ = X·Z + (degree ≤ 4) with Z = X + 1 + 2σ₄Y + 4σ₄σ₅Y². If it were constant, Z would be too, and Z's four top coefficients force η = 0 (`alg_Z`, `g_nonconst`).
  - If Y is constant, the line is real and W = 0. Then a′ and c′ − 143·a′ are combinations of X², X and U, of degrees 8, 4 and 2, and no nonzero combination of the two is constant (`alg_flat`, `flat_exact`).

`round_no_line_all` puts the cases together; `v10_round_no_line_all` applies it to every round of v1.0.

Planes needed two more claims, now settled: L2′ (no line of H₁ or H₂ maps into a plane under the inverse steps) is K4 and K5, and L3 (d, or b − 744·d, constant on no plane) is not needed, since a plane that fixes (b′, d′) contains a line along which a moves.

## The test primes

The toy searches take the cross-mix constants mod p. At p = 31 the first XOR's mask 744·d is 0, since 744 = 24·31. At p = 7 the second's mask 168·b′ is 0, since 168 = 24·7. So before 4 December no search had both XORs active.

p = 127 = 2⁷ − 1 is the smallest Mersenne prime where both masks are nonzero. At p = 127:
- the direct search finds no hyperplane mapped onto a hyperplane, among all 262,209,280;
- the slice maps behave as at p = 31.

| Check | p = 7 | p = 31 | p = 127 |
|---|---|---|---|
| hyperplanes through the round (real XOR) | 0 of 2,800 | 0 of 954,304 | 0 of 262,209,280 |
| L1 failures (lines) | 4, chance level | 0 | not run (4 × 10¹² lines) |
| H₁ lines into a hyperplane | 3, chance level | 0 | 0 |
| H₂ lines into a hyperplane | 6 | 2, the exceptional lines | 2, the exceptional lines |
| H₁ or H₂ lines into a plane | 0 | 0 | 0 |

At p = 7 a line has only 7 points, so a few coincidences are expected: about 8 for L1 and about 8 for the slice lines.

## Files and how to run

| File | Contents |
|---|---|
| `xorfree.c` | the model, with a self-test of the slice formulas, and every check above |
| `degrees.py` | the degree table, with exact polynomials at 2¹²⁷ − 1 |
| `special_lines.c` | L1 on every special line at a small prime p ≡ 3 (mod 4) with 16 ∣ p + 1 |
| `lines.py`, `lines_model.py` | the forward degrees along lines at 2¹²⁷ − 1, generic and special (`lines.out`) |
| `results.txt` | all outputs; the full ones are in the `.out` files |

```sh
gcc -O3 -fopenmp -o xorfree xorfree.c
./xorfree 3 l1l3; ./xorfree 3 l2; ./xorfree 3 hyp     # p = 7, instant
./xorfree 5 l1l3                                     # p = 31, about 2 minutes on 2 cores
./xorfree 5 l2; ./xorfree 5 hyp                      # seconds
./xorfree 7 l2                                       # p = 127, about 3 minutes
./xorfree 7 hyp                                      # p = 127, about 2 minutes
python3 degrees.py
gcc -O3 -fopenmp -o special_lines special_lines.c
./special_lines 31; ./special_lines 47               # about 1 and 10 minutes on 2 cores
python3 lines.py > lines.out
```
