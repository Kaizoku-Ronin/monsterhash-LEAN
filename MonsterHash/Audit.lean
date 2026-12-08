/-
Trust audit: every headline theorem depends only on Lean's three standard
axioms (propext, Classical.choice, Quot.sound) — no `sorry`, no `native_decide`,
no custom axioms.  `lake build` prints these lines.
-/
import MonsterHash.KAT
import MonsterHash.Shortcut
import MonsterHash.TwoRounds
import MonsterHash.RightPairs
import MonsterHash.CrossMix
import MonsterHash.TheoremG
import MonsterHash.Preimage
import MonsterHash.LinearFold
import MonsterHash.LinearTrails
import MonsterHash.M127
import MonsterHash.Instances
import MonsterHash.KAT10
import MonsterHash.ShapeExact
import MonsterHash.KATModes
import MonsterHash.ShapeRound
import MonsterHash.ShapePlane
import MonsterHash.ShapeLine
import MonsterHash.ShapeLineSpecial
import MonsterHash.ShapeLineFixed
import MonsterHash.ShapeThreeSteps
import MonsterHash.Tier521
import MonsterHash.KAT521

-- Theorem A (word level and round level)
#print axioms MonsterHash.xorRepair_involutive
#print axioms MonsterHash.xorShipped_collision
#print axioms MonsterHash.Round.round_injective
#print axioms MonsterHash.Round.round_surjective
#print axioms MonsterHash.V08.rotl61_mul
#print axioms MonsterHash.Instances.rotl_mul
#print axioms MonsterHash.V08.key_valid
#print axioms MonsterHash.V08.permute_eq
#print axioms MonsterHash.V08.permute_injective
#print axioms MonsterHash.V08.permute_surjective
#print axioms MonsterHash.V08.shipped_round_collision
-- Theorem B
#print axioms MonsterHash.Fold.max_differential
#print axioms MonsterHash.Fold.nonmirror_le_six
#print axioms MonsterHash.fold_max_differential_of_prime
#print axioms MonsterHash.monsterhash_fold_differential
#print axioms MonsterHash.monsterhash_fold_mirror_attained
-- Number theory and the bridge to the real hash
#print axioms MonsterHash.fermat
#print axioms MonsterHash.modulus_of_prime
#print axioms MonsterHash.P61_prime
#print axioms MonsterHash.Hash.kat_empty_256
-- Theorem C: the one-round shortcut
#print axioms MonsterHash.Shortcut.shortcut
#print axioms MonsterHash.Shortcut.T0_injective
#print axioms MonsterHash.Shortcut.three_halves_ok
#print axioms MonsterHash.Instances.v08_shortcut
#print axioms MonsterHash.Instances.abc_round0_pair
#print axioms MonsterHash.Instances.rkAbc_eq
-- Theorem D: two rounds
#print axioms MonsterHash.TwoRounds.round_cost
#print axioms MonsterHash.Round.action_m01_ne_zero
#print axioms MonsterHash.TwoRounds.two_rounds_noncopies
#print axioms MonsterHash.TwoRounds.no_two_round_copy_trail
#print axioms MonsterHash.Instances.v08_two_rounds_noncopies
#print axioms MonsterHash.Instances.v08_two_rounds_noncopies_shipped
-- Theorem E: two rounds, counted
#print axioms MonsterHash.RightPairs.fold_row_inj
#print axioms MonsterHash.RightPairs.pattern
#print axioms MonsterHash.RightPairs.feistel_bound
#print axioms MonsterHash.RightPairs.two_round_right_pairs
#print axioms MonsterHash.Instances.v08_two_round_right_pairs
-- Theorem F: the y-axis twin does not survive the cross-mix; two rounds cost at least 7
#print axioms MonsterHash.CrossMix.twin_bound
#print axioms MonsterHash.CrossMix.twin_round_bound
#print axioms MonsterHash.CrossMix.two_round_cost
#print axioms MonsterHash.Instances.v08_twin_round_bound
#print axioms MonsterHash.Instances.v08_two_round_cost
-- Theorem G: every one-round trail through the cross-mix; every two-round trail
#print axioms MonsterHash.Poly.roots_le
#print axioms MonsterHash.Rules.RCf
#print axioms MonsterHash.Rules.RCb
#print axioms MonsterHash.Rules.preX
#print axioms MonsterHash.Rules.NQb1
#print axioms MonsterHash.Rules.YNYstep
#print axioms MonsterHash.Rules.col2step
#print axioms MonsterHash.TheoremG.through_crossmix
#print axioms MonsterHash.TheoremG.two_round_bound
#print axioms MonsterHash.Instances.v08_two_round_bound
-- Theorem H: the fold is at most 6-to-1 (δ_c ≤ 6/p²); attained at p = 43
#print axioms MonsterHash.Preimage.groots_le
#print axioms MonsterHash.Preimage.same_sign_le_two
#print axioms MonsterHash.Preimage.opp_sign_le_four
#print axioms MonsterHash.Preimage.zero_d_le_six
#print axioms MonsterHash.Preimage.preimages_le_six
#print axioms MonsterHash.Preimage.preimages_le_six_of_prime
#print axioms MonsterHash.Preimage.monsterhash_fold_preimages
#print axioms MonsterHash.Preimage.six_attained
-- Linear cryptanalysis: the fold's first-word approximations, exactly; Theorem I (active folds)
#print axioms MonsterHash.LinearFold.first_word_exact
#print axioms MonsterHash.LinearTrails.feistel_two_active
#print axioms MonsterHash.LinearTrails.xm_nonzero
#print axioms MonsterHash.LinearTrails.round_two_active
#print axioms MonsterHash.LinearTrails.chain_active
-- 2^127 - 1: prime; Theorems A–I for it
#print axioms MonsterHash.P127_prime
#print axioms MonsterHash.m127_fold_differential
#print axioms MonsterHash.m127_fold_preimages
#print axioms MonsterHash.m127_first_word
#print axioms MonsterHash.Instances.modulus127
#print axioms MonsterHash.Instances.key127_valid
#print axioms MonsterHash.Instances.m127_round_bijective
#print axioms MonsterHash.Instances.m127_shortcut
#print axioms MonsterHash.Instances.m127_two_rounds_noncopies
#print axioms MonsterHash.Instances.m127_two_round_right_pairs
#print axioms MonsterHash.Instances.m127_twin_round_bound
#print axioms MonsterHash.Instances.m127_two_round_cost
#print axioms MonsterHash.Instances.m127_two_round_bound
-- MonsterHash v1.0: the sponge over 2^127 - 1 (V10.lean, KAT10.lean)
#print axioms MonsterHash.V10.key_valid
#print axioms MonsterHash.V10.rk_eq_derive
#print axioms MonsterHash.V10.roundBits_eq
#print axioms MonsterHash.V10.perm_injective
#print axioms MonsterHash.V10.perm_surjective
#print axioms MonsterHash.V10.decode_encode
#print axioms MonsterHash.V10.encode_injective
#print axioms MonsterHash.V10.encode_ne_nil
#print axioms MonsterHash.V10.encode_last_ne_zero
#print axioms MonsterHash.V10.perm_trail_bound
#print axioms MonsterHash.V10.KAT.kat_perm_zero
#print axioms MonsterHash.V10.KAT.kat_empty
-- Theorem J: the affine shape of one and two Feistel steps, at every modulus
#print axioms MonsterHash.Shape.affine_iff
#print axioms MonsterHash.Shape.sign_lemma
#print axioms MonsterHash.Shape.G_not_affine
#print axioms MonsterHash.Shape.gμ_affine_plane
#print axioms MonsterHash.Shape.line_one_step
#print axioms MonsterHash.Shape.line_one_step_of
#print axioms MonsterHash.Shape.hyperplane_one_step
#print axioms MonsterHash.Shape.hyperplane_one_step_of
#print axioms MonsterHash.Shape.plane_one_step_iff
#print axioms MonsterHash.Shape.two_steps_plane
#print axioms MonsterHash.Shape.two_steps_unique
#print axioms MonsterHash.Shape.two_steps_plane_iff
#print axioms MonsterHash.Shape.two_steps_no_line
#print axioms MonsterHash.Shape.two_steps_no_hyperplane
-- Theorems J5, J6: nothing survives three Feistel steps; no line or hyperplane survives four
#print axioms MonsterHash.Shape.three_steps_Rfixed
#print axioms MonsterHash.Shape.three_steps_Lfixed
#print axioms MonsterHash.Shape.fwd3_eval
#print axioms MonsterHash.Shape.q3_exact
#print axioms MonsterHash.Shape.three_steps_core
#print axioms MonsterHash.Shape.three_steps_no_line
#print axioms MonsterHash.Shape.three_steps_no_hyperplane
#print axioms MonsterHash.Shape.bd_plane_three
#print axioms MonsterHash.Shape.three_steps_rank1
#print axioms MonsterHash.Shape.three_steps_no_plane
#print axioms MonsterHash.Shape.v10_three_steps_no_line
#print axioms MonsterHash.Shape.v10_three_steps_no_plane
#print axioms MonsterHash.Shape.v10_three_steps_no_hyperplane
#print axioms MonsterHash.Shape.q4_exact
#print axioms MonsterHash.Shape.four_steps_core
#print axioms MonsterHash.Shape.four_steps_no_line
#print axioms MonsterHash.Shape.four_steps_no_hyperplane
#print axioms MonsterHash.Shape.v10_four_steps_no_line
#print axioms MonsterHash.Shape.v10_four_steps_no_hyperplane
-- MonsterHash v1.0 modes: domain separation, injective input encodings, the AEAD recipe
#print axioms MonsterHash.V10.Modes.tags_distinct
#print axioms MonsterHash.V10.Modes.tags_lt
#print axioms MonsterHash.V10.Modes.iv_inj
#print axioms MonsterHash.V10.Modes.xof_encode_inj
#print axioms MonsterHash.V10.Modes.mac_encode_inj
#print axioms MonsterHash.V10.Modes.kdf_encode_inj
#print axioms MonsterHash.V10.Modes.stream_encode_inj
#print axioms MonsterHash.V10.Modes.xofU_prefix
#print axioms MonsterHash.V10.Modes.aead_correct
#print axioms MonsterHash.V10.Modes.KAT.kat_xof_empty_20
-- Theorem K: no hyperplane survives a whole round, through the XOR
#print axioms MonsterHash.PolyAlg.Exact.mul
#print axioms MonsterHash.PolyAlg.Exact.p_le
#print axioms MonsterHash.PolyAlg.lin4_exact
#print axioms MonsterHash.Shape.out4_eval
#print axioms MonsterHash.Shape.step_rd
#print axioms MonsterHash.Shape.pattern_moving
#print axioms MonsterHash.Shape.pattern_still
#print axioms MonsterHash.Shape.hstar
#print axioms MonsterHash.Shape.cmi_lift2
#print axioms MonsterHash.Shape.cmi_lift1
#print axioms MonsterHash.Shape.core_no_hyperplane
#print axioms MonsterHash.Shape.round_no_hyperplane
#print axioms MonsterHash.Shape.slices_key127
#print axioms MonsterHash.Shape.v10_round_no_hyperplane
-- Theorem K, planes: no plane survives a whole round, through the XOR
#print axioms MonsterHash.Shape.hline
#print axioms MonsterHash.Shape.pattern_lifted
#print axioms MonsterHash.Shape.pattern_H2
#print axioms MonsterHash.Shape.pattern_H1
#print axioms MonsterHash.Shape.lifted2
#print axioms MonsterHash.Shape.lifted1
#print axioms MonsterHash.Shape.plane_kill
#print axioms MonsterHash.Shape.core_no_plane
#print axioms MonsterHash.Shape.round_no_plane
#print axioms MonsterHash.Shape.excOK_127
#print axioms MonsterHash.Shape.v10_round_no_plane
-- Theorem K, lines: generic directions (ζ¹⁶ ∉ 𝔽ₚ, or ζ = 0 and η⁸ ∉ 𝔽ₚ)
#print axioms MonsterHash.Shape.fwd_eval
#print axioms MonsterHash.Shape.fwd_top
#print axioms MonsterHash.Shape.fwd4_topA
#print axioms MonsterHash.Shape.fwd4_topB
#print axioms MonsterHash.Shape.ag_exact
#print axioms MonsterHash.Shape.line_core_generic
#print axioms MonsterHash.Shape.round_no_line_generic
#print axioms MonsterHash.Shape.v10_round_no_line_generic
-- Theorem K, lines: (c, d) moving after the SL(2) step, the special slopes included
#print axioms MonsterHash.Shape.para_chain
#print axioms MonsterHash.Shape.para_zeta
#print axioms MonsterHash.Shape.xy_big
#print axioms MonsterHash.Shape.ag_exact_var
#print axioms MonsterHash.Shape.lineQ_exact_dmove
#print axioms MonsterHash.Shape.line_core_of
#print axioms MonsterHash.Shape.round_line_core
#print axioms MonsterHash.Shape.round_no_line_dmove
#print axioms MonsterHash.Shape.lineQ_exact_horiz
#print axioms MonsterHash.Shape.lineQ_exact_horiz_tie
#print axioms MonsterHash.Shape.half_count
#print axioms MonsterHash.Shape.line_core_horiz
#print axioms MonsterHash.Shape.round_no_line_cdmove
-- Theorem K, lines: (c, d) fixed after the SL(2) step; every line
#print axioms MonsterHash.Shape.fwd_coeffs
#print axioms MonsterHash.Shape.alg_x
#print axioms MonsterHash.Shape.alg_Z
#print axioms MonsterHash.Shape.alg_flat
#print axioms MonsterHash.Shape.ap_exact_var
#print axioms MonsterHash.Shape.g_nonconst
#print axioms MonsterHash.Shape.flat_exact
#print axioms MonsterHash.Shape.fixed_core
#print axioms MonsterHash.Shape.lineQ_exact_fixed
#print axioms MonsterHash.Shape.round_no_line_cdfixed
#print axioms MonsterHash.Shape.nz_sl2
#print axioms MonsterHash.Shape.round_no_line_all
#print axioms MonsterHash.Shape.v10_round_no_line_all
-- The high-security modulus 2^521 − 1: primality, and Theorems A–K there
#print axioms MonsterHash.lucas_cert528
#print axioms MonsterHash.P521_prime
#print axioms MonsterHash.P521_good
#print axioms MonsterHash.Tier521.key521_valid
#print axioms MonsterHash.Tier521.rotl521_mul
#print axioms MonsterHash.Tier521.m521_round_bijective
#print axioms MonsterHash.Tier521.m521_fold_differential
#print axioms MonsterHash.Tier521.m521_shortcut
#print axioms MonsterHash.Tier521.m521_two_rounds_noncopies
#print axioms MonsterHash.Tier521.m521_two_round_right_pairs
#print axioms MonsterHash.Tier521.m521_twin_round_bound
#print axioms MonsterHash.Tier521.m521_two_round_bound
#print axioms MonsterHash.Tier521.m521_fold_preimages
#print axioms MonsterHash.Tier521.m521_first_word
#print axioms MonsterHash.Tier521.m521_two_steps
#print axioms MonsterHash.Tier521.m521_three_steps
#print axioms MonsterHash.Tier521.m521_four_steps
#print axioms MonsterHash.Tier521.slices_key521
#print axioms MonsterHash.Tier521.excOK_521
#print axioms MonsterHash.Tier521.m521_round_no_hyperplane
#print axioms MonsterHash.Tier521.m521_round_no_plane
#print axioms MonsterHash.Tier521.m521_round_no_line
-- MonsterHash-521, the high-security tier (draft of 7 December 2026)
#print axioms MonsterHash.V521.key_valid
#print axioms MonsterHash.V521.rk_eq_derive
#print axioms MonsterHash.V521.keys_distinct
#print axioms MonsterHash.V521.roundBits_eq
#print axioms MonsterHash.V521.perm_injective
#print axioms MonsterHash.V521.perm_surjective
#print axioms MonsterHash.V521.decode_encode
#print axioms MonsterHash.V521.encode_injective
#print axioms MonsterHash.V521.encode_ne_nil
#print axioms MonsterHash.V521.encode_last_ne_zero
#print axioms MonsterHash.V521.IV_inj
#print axioms MonsterHash.V521.round_no_hyperplane
#print axioms MonsterHash.V521.round_no_plane
#print axioms MonsterHash.V521.round_no_line
#print axioms MonsterHash.V521.perm_trail_bound
#print axioms MonsterHash.V521.KAT.kat_perm_zero
#print axioms MonsterHash.V521.KAT.kat_empty
#print axioms MonsterHash.V521.KAT.kat_empty32
