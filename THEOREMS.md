# MonsterHash in Lean 4: theorem index

Every theorem in this file is checked by Lean's kernel when `lake build` runs. The [README](README.md) explains how to read a Lean statement; this file lists every theorem, in plain words, with the Lean names to look up and short notes on how the harder ones are proved. The letters A to K follow the MonsterHash proof program, and P, M, V and T mark the theorems about specific primes and about the hash models.

Theorems B to K are proved for a **general modulus**: every prime p ≡ 3 (mod 4) above a small bound, and every round key that meets the conditions below. `Instances.lean` and `Tier521.lean` apply them at 2⁶¹ − 1 (version 0.8), 2¹²⁷ − 1 (v1.0) and 2⁵²¹ − 1 (MonsterHash-521).

## Round keys

Everything a round key decides is collected in a `Key p` (`Round.lean`):
- the SL(2) matrix M;
- the rotation's two multipliers, ra on a and rd on d;
- the cross-mix's two XOR steps.

The theorems use two conditions on a key:

- **`Key.Lin`**: three conditions on the linear part, with nothing assumed about the XOR steps, so the round as shipped qualifies.
  - det M = 1;
  - M's top-right entry is nonzero;
  - ra · rd = 1.
- **`Key.Valid`**: `Key.Lin`, and both XOR steps are involutions for every mask. Then the round is a bijection.

v0.8's keys satisfy both conditions, with the repaired XOR (`V08.key_valid`). The same holds for the 127-bit port of v0.8's round (`Instances.key127_valid`).

## The theorems

| | Statement | Lean name |
|---|---|---|
| A1 | The shipped XOR step `(b ^ X) % p` collides for every key word 0 < X < p: the inputs X and p ⊕ X both map to 0. | `xorShipped_collision` |
| A2 | The repaired step, which leaves b in place when b ⊕ X = p, is an involution and hence a bijection of [0, p). This holds for every p = 2ᵏ − 1. | `xorRepair_involutive` |
| A3 | The 61-bit rotation in `permute_v07` is multiplication by 2^shift mod p. The same holds for every word size: a k-bit rotation by s is multiplication by 2ˢ mod 2ᵏ − 1. | `V08.rotl61_mul`, `Instances.rotl_mul` |
| A4 | For every valid key, at every modulus, the round is a bijection of (𝔽ₚ)⁴. The proof constructs the inverse explicitly. So with the repair, v0.8's round is a bijection for every round key. | `Round.round_injective`, `Round.round_surjective`, `V08.permute_injective`, `V08.permute_surjective` |
| A5 | The round as shipped is not a bijection. Two explicit states collide under round key `0x58b90bfbea0f`, and the kernel checks this. | `V08.shipped_round_collision` |
| B1 | For a mirror pair Δ = Δ′ = (a, 0) or (0, b), the solutions of F(z + Δ) − F(z) = Δ′ form exactly one line: p points. | `Fold.mirror_x_count`, `Fold.mirror_y_count` |
| B2 | Every other pair has **at most 6** solutions. An earlier draft had 16; 6 is tight at every prime p ≡ 3 (mod 4) from 31 to 131. | `Fold.nonmirror_le_six` |
| B3 | So the fold's maximum differential probability is exactly 1/p, reached only at mirror pairs. This holds for every prime p ≡ 3 (mod 4) with p ≥ 7. | `fold_max_differential_of_prime` |
| B4 | It also holds **unconditionally** for MonsterHash's modulus p = 2⁶¹ − 1. | `monsterhash_fold_differential`, `monsterhash_fold_mirror_attained` |
| C1 | **One full round has a computable shortcut.** For every key whose SL(2) matrix has determinant 1 there is a differential that random inputs satisfy with probability about 2/p³: about 2⁻¹⁸² at 2⁶¹ − 1 and 2⁻³⁸⁰ at 2¹²⁷ − 1. Yet 2p inputs satisfying it are given by a closed formula that takes microseconds to evaluate. For α = 3/2 the formula needs no square root. The XOR steps play no part, so this holds for the round as shipped too. | `Shortcut.shortcut`, `Instances.v08_shortcut` |
| C2 | Different parameters give different inputs, so the formula really yields 2p of them. | `Shortcut.T0_injective` |
| C3 | A concrete pair at round 0 of hashing "abc", checked by the kernel. | `Instances.abc_round0_pair` |
| D1 | **Every round costs at least 3 equations.** If a Feistel step's two inputs differ, its folds impose at least 3 equations over 𝔽ₚ: 0 for a fold that sees no difference, 1 for one that copies it, 2 otherwise. This holds for every trail, whatever happens in the XORs. | `TwoRounds.round_cost` |
| D2 | v0.8's SL(2) matrix has a nonzero top-right entry for every round key once p > 2¹⁶. So the SL(2) step moves every x-aligned difference off the axis. The general theorems take this as part of `Key.Lin`. | `Round.action_m01_ne_zero` |
| D3 | **No two-round shortcut of Theorem C's kind.** If two consecutive rounds keep the XORs out of play, at least two folds in the second round change their difference. So Theorem C's trail cannot cover two rounds. This holds for any two keys with `Key.Lin`, which covers the repaired round and the round as shipped. | `TwoRounds.two_rounds_noncopies`, `TwoRounds.no_two_round_copy_trail`, `Instances.v08_two_rounds_noncopies`, `Instances.v08_two_rounds_noncopies_shipped` |
| E1 | The fold is injective along every horizontal line y = y₀ with y₀ ≠ m. | `RightPairs.fold_row_inj` |
| E2 | In the second round of a two-round trail that keeps the XORs out of play, the trail's linear algebra leaves three shapes: two adjacent folds with at most 6 solutions each; such a fold, a horizontal mirror line, then another such fold; or such a fold followed by two horizontal mirror lines. | `RightPairs.pattern` |
| E3 | Each shape lets at most 36 states through the second round's Feistel step. | `RightPairs.feistel_bound` |
| E4 | **Two rounds leave no family of right pairs.** For a valid first key, any second key with `Key.Lin`, any nonzero input difference and any two-round trail that keeps the XORs out of play, at most 36 of the p⁴ states follow the trail. That is a probability of at most about 2⁻²³⁹ at 2⁶¹ − 1 and 2⁻⁵⁰³ at 2¹²⁷ − 1. Theorem C's one-round trail has 2p. | `RightPairs.two_round_right_pairs`, `Instances.v08_two_round_right_pairs` |
| F1 | **Theorem C's twin does not survive the cross-mix.** The twin runs along the y-axis, with 2p pairs through the Feistel step. Its difference lands in b and d, which the cross-mix's own fold reads. Consider any trail whose folds 2–4 sit on horizontal mirror lines and whose cross-mix fold sees a nonzero d-difference: at most 4 states follow it through the Feistel step and that fold. | `CrossMix.twin_bound` |
| F2 | So for every key with `Key.Lin` and every α ≠ 0, at most 4 states follow the twin with a given output difference of the cross-mix's fold. | `CrossMix.twin_round_bound`, `Instances.v08_twin_round_bound` |
| F3 | **Every two-round trail costs at least 7 equations**, whatever happens in the XORs, for a valid first key. | `CrossMix.two_round_cost`, `Instances.v08_two_round_cost` |
| G1 | **Root bound.** A polynomial over 𝔽ₚ with n coefficients, not all zero, has at most n − 1 roots. Proved with divided differences; cubic and quartic forms are corollaries. | `Poly.roots_le`, `Poly.cubic_roots`, `Poly.quartic_roots` |
| G2 | **Counting by pinning.** Two consecutive fold inputs fix the state. A count adds one input coordinate at a time. Once the earlier coordinates are fixed, each new one has a bounded number of values:<br>• a Feistel relation: 1<br>• the side of m along a row: 2<br>• a quadratic along a row or column: 2<br>• a preimage quartic: 8<br>• a cubic, forward or backward: 12<br>• a column quadratic: 4<br>• the quartic for a fold that sees no difference: 16, then 4 | `Know.img_final`, `Rules.rowF2`, `Rules.rowF1`, `Rules.colF1`, `Rules.preX`, `Rules.RCf`, `Rules.RCb`, `Rules.CQf`, `Rules.NQb1`, `Rules.NQb2` |
| G3 | Three special steps:<br>• the cross-mix fold reading y₃ = m, where F₂(x, m) = m;<br>• a quartic for the YYNY trails: 32;<br>• two column equations sharing one unknown: 4. | `Rules.Mstep`, `Rules.YNYstep`, `Rules.col2step` |
| G4 | **Every one-round trail through the cross-mix has at most 1536 right pairs.** This holds for every Feistel trail whose cross-mix fold sees a difference, and every output difference of that fold. A case tree splits the five folds by type: no difference, vertical mirror line, horizontal mirror line, or small. It closes 96 type combinations as contradictory and sends the other 67 to 68 generated certificates (`Certs.lean`). | `TheoremG.through_crossmix` |
| G5 | **Every two-round trail has at most 1536 right pairs** among the p⁴ states, for a valid first key, any second key with `Key.Lin` and any nonzero input difference. That is a probability of at most about 2⁻²³³ at 2⁶¹ − 1 and 2⁻⁴⁹⁷ at 2¹²⁷ − 1. If a round's cross-mix sees a difference, G4 bounds that round alone; otherwise Theorem E gives 36. | `TheoremG.two_round_bound`, `Instances.v08_two_round_bound` |
| H1 | **The fold is at most 6-to-1.** For any modulus satisfying B's hypotheses, every output of the fold has at most 6 preimages. So a uniform input hits any one output with probability at most 6/p², and two independent uniform inputs give the same output with probability at most 6/p². This is δ_c, the fold's output-uniformity parameter, which earlier analyses left unmeasured. | `Preimage.preimages_le_six` |
| H2 | It holds for every prime p ≡ 3 (mod 4), and unconditionally for p = 2⁶¹ − 1. | `Preimage.preimages_le_six_of_prime`, `Preimage.monsterhash_fold_preimages` |
| H3 | **6 is attained.** At p = 43 the output (38, 23) has 6 preimages, and the kernel checks them. At primes p ≡ 1 (mod 4) the bound fails: exhaustive counts reach 8. | `Preimage.six_attained` |
| I1 | **The fold's first-word linear approximations, exactly.** For every odd prime p, every w ≠ 0 and every input mask (u₁, u₂), the value w·F₁(x, y) − u₁x − u₂y equals one value t₀ for exactly 2p − 1 inputs and each other value for exactly p − 1. In character terms the correlation has size exactly 1/p. | `LinearFold.first_word_exact` |
| I2 | **A Feistel step needs two active folds.** A linear trail through the 4-round Feistel step with a nonzero mask activates at least 2 of its folds (2 is attained) and cannot lose its mask. | `LinearTrails.feistel_two_active` |
| I3 | The cross-mix, with the repaired XOR, cannot lose a nonzero mask, and neither can the SL(2) step (determinant 1) or the rotation. So a round trail with a nonzero mask activates at least 2 Feistel folds. | `LinearTrails.xm_nonzero`, `LinearTrails.round_two_active` |
| I4 | **Every r-round linear trail with a nonzero mask activates at least 2r folds**, for any round keys and any cross-mix constants. | `LinearTrails.chain_active` |
| J1 | **Where the fold's quadratic part is affine.** Write G = F − id for the fold: G = (X² − Y², 2\|X\|\|Y\|) with X = x − m, Y = y − m. For μ ≠ 0, μ·G is affine along a line exactly when μ₂ = 0 and the line runs along a diagonal (1, ±1), or μ₁ = 0 and the line is an axis through the centre. So G is affine along no line, and no nonzero μ·G is affine on a plane. This holds for every modulus satisfying `Modulus`. | `Shape.affine_iff`, `Shape.sign_lemma`, `Shape.G_not_affine`, `Shape.gμ_affine_plane` |
| J2 | **The shape of one Feistel step**, (L, R) ↦ (R, L + R + G(R)), at every modulus satisfying `Modulus`. It maps a line into a line exactly when the line's direction has no right half, and a hyperplane into a hyperplane exactly when its functional has no left half. It maps a plane into a plane exactly when the plane is in one of four families:<br>• R is fixed;<br>• R moves along a diagonal and the plane contains (0, 1, 0, 0);<br>• the plane lies in c = m and contains (1, 0, 0, 0);<br>• the plane lies in d = m and contains (1, 0, 0, 0).<br>Counted, that is (p + 1)p³ lines, 2p³ + 3p² planes and (p + 1)p hyperplanes: the numbers the exhaustive search found at p = 7 and p = 31. The count itself is checked by a script, not in Lean. | `Shape.line_one_step`, `Shape.line_one_step_of`, `Shape.hyperplane_one_step`, `Shape.hyperplane_one_step_of`, `Shape.plane_one_step_iff` |
| J3 | **Two Feistel steps keep exactly one plane**, {b = 0, d = m}, and map it onto {b = m, d = −1}. | `Shape.two_steps_plane_iff`, `Shape.two_steps_plane`, `Shape.two_steps_unique` |
| J4 | **Two Feistel steps keep no line and no hyperplane.** | `Shape.two_steps_no_line`, `Shape.two_steps_no_hyperplane` |
| J5 | **Three Feistel steps keep nothing**: no line, no plane and no hyperplane, at every prime p ≡ 3 (mod 4) above 64. Along a line, with each fold's sign fixed, the halves after three steps are polynomials. A functional of the output that sees their top coefficient has exact degree 8, 4 or 2. The top is ζ⁸ or ζ⁴ when the line's right half moves along ζ, and η⁴ or η² when the right half is fixed and the left half moves along η, all in 𝔽ₚ[i] up to conjugation. The product over the 8 sign patterns then has degree at most 64, so it cannot vanish on all of 𝔽ₚ. There is always room to pick such a functional, or such a line, using (1, 0) or (2, 1): Im((2 + i)⁴) = 24 and Im((2 + i)⁸) = −336. The one exception is a plane with a direction that has no right half, whose target has a functional with no right half. Theorem J1 settles it.<br>• If that functional is (1, 0), a second use of J1 fails.<br>• If it is (0, 1), the plane is {b = 0, d = m}, the one that survives two steps. Five explicit points show that the third step moves the target's other functional. | `Shape.three_steps_no_line`, `Shape.three_steps_no_plane`, `Shape.three_steps_no_hyperplane`, `Shape.three_steps_core`, `Shape.three_steps_rank1`, `Shape.bd_plane_three`, `Shape.v10_three_steps_no_line`, `Shape.v10_three_steps_no_plane`, `Shape.v10_three_steps_no_hyperplane` |
| J6 | **Four Feistel steps keep no line and no hyperplane**, at every prime p ≡ 3 (mod 4) above 256. The count is the same, with degrees up to 16 and 16 sign patterns; Im((2 + i)¹⁶) = 2⁵·3·7·17·31. Planes through four steps are only searched (see the limits below). | `Shape.four_steps_no_line`, `Shape.four_steps_no_hyperplane`, `Shape.v10_four_steps_no_line`, `Shape.v10_four_steps_no_hyperplane` |
| K1 | **Where the inverse cross-mix needs no XOR.** On the hyperplane d′ = 168·b′ of the cross-mix's output, the inverse cross-mix gives (b, d) = (b′, 0). On b′ = 0 it gives (744·d′, d′). Both follow from x ⊕ x = 0, x ⊕ 0 = x and 0 ⊕ X = X, which the repaired XOR has at 2¹²⁷ − 1. | `Shape.cmi_lift2`, `Shape.cmi_lift1`, `Shape.slices_key127` |
| K2 | **Four inverse Feistel steps keep no line of fixed b and d inside a hyperplane**, when a moves along the line, or when only c moves and b = d = 0. Fix each fold's sign and the four coordinates become polynomials whose exact degrees differ, between 2 and 16. A nonzero functional is then constant at no more than 16 points per sign pattern, so at no more than 256 points in all, for p > 256. | `Shape.hstar`, `Shape.pattern_moving`, `Shape.pattern_still`, `PolyAlg.Exact.p_le` |
| K3 | **No round maps a hyperplane onto a hyperplane**, XOR included, for every prime p ≡ 3 (mod 4) with p > 256 and every valid key with K1's XOR facts. In particular no round of MonsterHash v1.0 does. The proof uses only K1's four facts about the XOR. | `Shape.core_no_hyperplane`, `Shape.round_no_hyperplane`, `Shape.v10_round_no_hyperplane` |
| K4 | **Lines of the slices along which b′ or d′ moves.** On such a line of d′ = 168·b′ or of b′ = 0, the inverse cross-mix gives a curve of degree 2, and four inverse Feistel steps then give coordinates of exact degrees (32, 31, 16, 15) for each of the 32 sign patterns. So the image lies in no hyperplane for p > 1024. On b′ = 0 the top coefficient is κ·Ud² with κ ∈ {292408369, −293515439}, so that case needs p > 2³⁰. | `Shape.pattern_lifted`, `Shape.pattern_H2`, `Shape.pattern_H1`, `Shape.lifted2`, `Shape.lifted1` |
| K5 | **The exceptional lines.** K2 extends to every line of fixed b and d except those with b = −1 on which only c moves and the second inverse step folds at the centre m. Their image lies in the hyperplane d = 0. At 2¹²⁷ − 1 only two of them come out of K1's slices (d = 0, a ∈ {1, −2}); the kernel finds four image points on each whose differences have nonzero determinant, so neither image lies in a plane. | `Shape.pattern_still'`, `Shape.hline`, `Shape.plane_kill`, `Shape.excOK_127` |
| K6 | **No round maps a plane onto a plane**, XOR included, for every prime p ≡ 3 (mod 4) with p > 2³⁰ whose exceptional lines lie in no plane, and every valid key with K1's XOR facts. In particular no round of MonsterHash v1.0 does. A plane either contains a line of one of K1's slices or fixes (b′, d′), and K2, K4 and K5 rule out each case. | `Shape.core_no_plane`, `Shape.round_no_plane`, `Shape.v10_round_no_plane` |
| K7 | **No round maps a line onto a line, outside 24 special directions**, for every prime p ≡ 3 (mod 4) above 1024 and every key with `Key.Lin`. The XOR is not used. Run the line forward from the SL(2) step and fix each fold's sign. Then R − m is a polynomial over 𝔽ₚ[i] that each Feistel step squares, conjugating when the sign is −1. If the (c, d)-direction ζ has ζ¹⁶ ∉ 𝔽ₚ, a′ has exact degree 32 and c′ − 143·a′ exact degree 24. If (c, d) is fixed and the (a, b)-direction η has η⁸ ∉ 𝔽ₚ, the degrees are 16 and 12. Either way no nonzero combination of a′ and c′ is constant on the line, but a line mapped onto a line needs one. The special directions are ζ¹⁶ ∈ 𝔽ₚ (16 slopes at 2¹²⁷ − 1), or ζ = 0 with η⁸ ∈ 𝔽ₚ (8 slopes). | `Shape.fwd_top`, `Shape.fwd4_topA`, `Shape.fwd4_topB`, `Shape.ag_exact`, `Shape.line_core_generic`, `Shape.round_no_line_generic`, `Shape.v10_round_no_line_generic` |
| K8 | **No round maps any line into a line**, for every prime p ≡ 3 (mod 4) above 1025 and every key with `Key.Lin`. In particular no round of MonsterHash v1.0 does. The XOR is not used. The special directions need more of the polynomials than their tops: write R₂ − m = U + iW and R₃ − m = X + iY.<br>• **(c, d) moves along the line** after the SL(2) step. If X or Y had degree at most 4, R₂ − m would stay on a line of direction 1, i or 1 ± i, which forces ζ to be real. So off the horizontal, a′ and c′ − 143·a′ have exact degrees 2(deg X + deg Y) and deg X + 2·deg Y. On the horizontal (d fixed), the degrees separate for one value of the first fold's sign. The line takes that value at p/2 points or more, yet the product over the 16 patterns that separate has degree at most 512.<br>• **(c, d) is fixed** and (a, b) moves along η. If η⁴ ∉ 𝔽ₚ, Y has degree 4 and X is not constant, so the degrees separate. If η⁴ ∈ 𝔽ₚ, X has degree 4. With deg Y = 3 the degrees separate. With deg Y = 1 or 2, a′ has degree 8 + 2·deg Y, and c′ − 143·a′ = X·Z + (degree ≤ 4) is not constant: Z's four top coefficients would force η = 0. With Y constant, the line is real and W = 0. Then everything is a combination of X², X and U, of degrees 8, 4 and 2. | `Shape.round_no_line_cdmove`, `Shape.round_no_line_cdfixed`, `Shape.round_no_line_all`, `Shape.v10_round_no_line_all` |
| M1 | **Theorems C–G for a family of moduli.** Every prime p ≡ 3 (mod 4) with p ≥ 7 satisfies `Modulus p`, the hypothesis of Theorems C–G. | `modulus_of_prime` |
| P1 | **2¹²⁷ − 1 is prime**, by a Lucas–Pocklington certificate with witness 43 and nested certificates for the five factors of p − 1 above 2000. So B, H and I1 hold for it too. | `P127_prime`, `m127_fold_differential`, `m127_fold_preimages`, `m127_first_word` |
| P2 | **Theorems A and C–G at 2¹²⁷ − 1.** The 127-bit port of v0.8's round has:<br>• v0.8's SL(2) matrices;<br>• rotation by any s ≤ 127 bits;<br>• the repaired XOR at 127 bits.<br>Its keys are valid, so the round is a bijection. C–G hold for every key at 2¹²⁷ − 1 that meets their conditions. | `Instances.modulus127`, `Instances.key127_valid`, `Instances.m127_round_bijective`, `Instances.m127_shortcut`, `Instances.m127_two_rounds_noncopies`, `Instances.m127_two_round_right_pairs`, `Instances.m127_twin_round_bound`, `Instances.m127_two_round_cost`, `Instances.m127_two_round_bound` |
| P3 | **2⁵²¹ − 1 is prime**, by a Lucas–Pocklington certificate with witness 3. Here p − 1 = 2·(2⁵²⁰ − 1) is a product of 29 primes, the largest of 88 bits. Each prime above 2000 in this tree has its own certificate, down to primes small enough for trial division: 29 certificates in all, counting the top one. The kernel checks them in a few seconds. | `P521_prime`, `P521_good`, `lucas_cert528` |
| P4 | **Theorems A–K at 2⁵²¹ − 1.** v0.8's round carried to 521-bit words has v0.8's SL(2) matrices, rotation by any s ≤ 521 bits, and the repaired XOR at 521 bits. Its keys are valid, so the round is a bijection. B–I hold there, and so do J (one to four Feistel steps) and K. K needs the repaired XOR's slice facts at 521 bits, and its exceptional lines checked at this prime: −1/744 lands above p/2 again, and four explicit points rule out the other case. None of this depends on the tier's round count. | `Tier521.modulus521`, `Tier521.key521_valid`, `Tier521.m521_round_bijective`, `Tier521.m521_shortcut`, `Tier521.m521_two_round_bound`, `Tier521.m521_three_steps`, `Tier521.m521_four_steps`, `Tier521.slices_key521`, `Tier521.excOK_521`, `Tier521.m521_round_no_hyperplane`, `Tier521.m521_round_no_plane`, `Tier521.m521_round_no_line` |
| V1 | **v1.0's round keys.** The 16 fixed keys are v0.8's `derive_round_key` with the message block set to 0, and every one is valid. | `V10.rk_eq_derive`, `V10.key_valid` |
| V2 | **v1.0's permutation is a bijection.** Each round computed with bit rotations, as an implementation computes it, is the general round at its key. | `V10.roundBits_eq`, `V10.perm_injective`, `V10.perm_surjective` |
| V3 | **v1.0's padding is sponge-compliant.** Decoding recovers every byte string, so different messages give different block sequences. Every message gives at least one block, and the last block is never zero. | `V10.decode_encode`, `V10.encode_injective`, `V10.encode_ne_nil`, `V10.encode_last_ne_zero` |
| V4 | **Every differential trail through the whole v1.0 permutation has at most 1536 right pairs** among the p⁴ ≈ 2⁵⁰⁸ inputs, for every nonzero input difference. | `V10.perm_trail_bound` |
| V5 | **v1.0's test vectors.** The Lean model reproduces the reference's 2 permutation vectors and 9 digests; the kernel re-checks two of them. | `V10.KAT.kat_perm_zero`, `V10.KAT.kat_empty` |
| V6 | **The modes are separated in the capacity.** v1.0's modes run four more functions on the same permutation (XOF, MAC, KDF, keystream), each starting from (0, 0, TAG, L). The five tags are distinct words below 2¹²⁰, so calls with different modes or different output lengths L < p start from different states. | `V10.Modes.tags_distinct`, `V10.Modes.tags_lt`, `V10.Modes.iv_inj` |
| V7 | **Each mode's input decodes uniquely.** Every absorbed field but the last carries its length (8 bytes), and keys fill whole blocks, so the absorbed string determines key, customization string, salt, nonce and message. With V3, different inputs give different block sequences. | `V10.Modes.xof_encode_inj`, `V10.Modes.mac_encode_inj`, `V10.Modes.kdf_encode_inj`, `V10.Modes.stream_encode_inj` |
| V8 | **The modes behave as specified.** The unbounded XOF's shorter outputs are prefixes of its longer ones, and decryption inverts the MonsterAEAD-1.0 recipe. The model reproduces the reference's 37 modes vectors; the kernel re-checks one. | `V10.Modes.xofU_prefix`, `V10.Modes.aead_correct`, `V10.Modes.KAT.kat_xof_empty_20` |
| T1 | **MonsterHash-521's round keys.** Its 29 fixed keys come from v1.0's derivation, with rotations of 5 to 516 bits. Every one is valid, and no two are equal. | `V521.rk_eq_derive`, `V521.key_valid`, `V521.keys_distinct` |
| T2 | **MonsterHash-521's permutation is a bijection.** Each round computed with 521-bit rotations is the general round at its key. | `V521.roundBits_eq`, `V521.perm_injective`, `V521.perm_surjective` |
| T3 | **MonsterHash-521's padding is sponge-compliant**, and its 64-byte and 32-byte digests start from different states. | `V521.decode_encode`, `V521.encode_injective`, `V521.encode_ne_nil`, `V521.encode_last_ne_zero`, `V521.IV_inj` |
| T4 | **No round of MonsterHash-521 maps a hyperplane, a plane or a line onto one of the same kind, and every trail through its permutation has at most 1536 right pairs** among the p⁴ ≈ 2²⁰⁸⁴ inputs. | `V521.round_no_hyperplane`, `V521.round_no_plane`, `V521.round_no_line`, `V521.perm_trail_bound` |
| T5 | **MonsterHash-521's test vectors.** The Lean model reproduces the reference's 2 permutation vectors and 18 digests (9 messages at each length). The kernel re-checks three of them. | `V521.KAT.kat_perm_zero`, `V521.KAT.kat_empty`, `V521.KAT.kat_empty32` |

The supporting number theory is proved from scratch here:

- Euclid's lemma
- Fermat's little theorem (`fermat`)
- −1 is not a square modulo a prime p ≡ 3 (mod 4)
- 2⁶¹ − 1 is prime (`P61_prime`), by a Lucas–Pocklington certificate with witness 37 that the kernel evaluates
- 2¹²⁷ − 1 is prime (`P127_prime`), the same way with witness 43
- 2⁵²¹ − 1 is prime (`P521_prime`), the same way with witness 3 and exponents up to 2⁵²⁸

## Is the model the real hash?

`V08.lean` models v0.8's round `permute_v07` line by line at p = 2⁶¹ − 1, with bit rotations and bit XORs. `V08.permute_eq` proves that this is the general round of `Round.lean` at the key `V08.key rk`. `Hash.lean` builds the complete v0.8 digest on top of `V08.permute`.

At build time, `KAT.lean` checks the digest against all 18 published vectors in the main repository's `python/tests/reference_v08.json`:
- it runs each vector through both the repaired round and the round as shipped, and all 36 checks pass;
- `Hash.kat_empty_256` re-checks the empty-message vector inside the kernel. Change one hex digit of that digest and the kernel rejects it.

For v1.0 the reference is `reference/monsterhash_v10.py`, written from the spec. `V10.roundBits` computes each round with bit rotations, as an implementation does, and `V10.roundBits_eq` proves it is the general round at that round's key. `KAT10.lean` checks the model against the reference's vectors in `reference/kat_v10.json`, two of them inside the kernel. Change one hex digit and the check fails.

## Limits in detail

It does not prove security.

- Theorem A says a round loses no information.
- Theorem B bounds a single call to the fold against one family of attacks.
- Theorem H bounds how far a single call to the fold is from uniform.
- Theorem I counts active folds in linear trails. It bounds each active fold's correlation only for masks that read the fold's first word (I1).

Theorem C is a shortcut through *one* round from a freely chosen state. Theorem D shows that kind of trail stops there. Theorem E bounds every two-round trail that keeps the XORs out of play by 36 right pairs. Theorem F shows that Theorem C's twin cannot get through the cross-mix's fold as a family. Theorem G covers every other trail: any trail whose cross-mix fold sees a difference has at most 1536 right pairs in that round alone, so every two-round trail has at most 1536.

A trail through more rounds has at most as many right pairs as its first two rounds, so the bound covers it too.

Limits of Theorem G:

- **It bounds trails, not differentials.** A trail fixes the difference at every fold. A differential fixes only the input and output differences, and sums over all the trails between them. How many trails can share an input and output difference is not bounded here.
- **1536 is far from tight.** Counts at p = 7, 11, 19 and 23 found no trail through the cross-mix with more than 10 right pairs. At p = 31 and 43 the families surveyed peak at 8. The proof's constant comes from multiplying worst cases step by step.
- **The XORs are not used.** A right pair here only has to match the additive differences. The XORs can only remove pairs, so the bound still holds.

None of these theorems says anything about:

- algebraic attacks that solve several rounds' equations at once
- linear cryptanalysis beyond counting active folds (Theorem I) and the first-word masks (I1)
- collisions or preimages of the full hash
- v0.8's mode. It is not a sponge: each block is XORed into all four words and also chooses that block's round keys. Theorems C–G compare two states under the same keys, so two messages that differ in a block are not covered.
- v1.0's generic security. v1.0 is a true sponge with fixed keys, so the theorems cover every pair of permutation inputs. The sponge indifferentiability theorem then gives about 2¹²⁷ against generic attacks, conditional on the permutation; that theorem is cited, not re-proved here.
- v1.0's round count. Sixteen rounds rests on experiments, not proofs (`experiments/round_count`): the cheapest known algebraic attack reaches the generic level at 10 rounds.
- MonsterHash-521's round count. Twenty-nine rounds rests on the same experiments, extrapolated further: the attack reaches the tier's 2²⁵⁶ claim at 19 rounds, and would need 28 if every fold sign came free (`experiments/round_count/e6_tier521.py`).
- planes through exactly four Feistel steps, without the cross-mix. Theorem J settles one and two steps at every modulus, three steps in every dimension above 64, and lines and hyperplanes through four steps above 256. Theorem K settles a whole round in every dimension:
  - hyperplanes, at every prime above 256;
  - planes, at every prime above 2³⁰ whose exceptional lines lie in no plane, 2¹²⁷ − 1 included;
  - lines, at every prime above 1025.

  Planes through four steps rest on exhaustive searches at p = 7 and p = 31, not on proofs. Those searches cover the round too, in every dimension, but one XOR mask is 0 at those primes. At p = 127, the first test prime where both masks are nonzero, the searches cover hyperplanes and the maps behind Theorem K (`experiments/invariants`, `experiments/round_xor`). Polynomial invariants and symmetries were also only searched for.
- quantum algorithms, which are not limited to differential trails

Two more limits:

- The 13 round constants are copied from the reference file, not recomputed; `SPEC-v1.0.md` records how they were derived.
- v0.8's XOR injection in the absorb step has the same edge case as the cross-mix, through the low 61 bits of its mask. It sits outside `permute_v07` and is not covered here. v1.0 absorbs by addition mod p, which has no such case.
