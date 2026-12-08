/-
The theorems at p = 2^521 − 1, the modulus of the high-security tier.

`M521.lean` proves 2^521 − 1 prime, so it satisfies `Modulus`: a prime p ≡ 3 (mod 4) with p ≥ 7.
Every theorem proved for a general modulus therefore holds at 2^521 − 1.  This file carries
v0.8's round to 521-bit words (`key521`: v0.8's SL(2) matrices, rotation by s ≤ 521 bits, the
repaired XOR at 521 bits with v0.8's masks 744·d and 168·b′) and instantiates:

* Theorem A: the round is a bijection for every round key and rotation amount;
* Theorems B and H: the fold's differentials and preimages;
* Theorems C–G: the shortcut and the two-round bounds, for every key;
* Theorem I1: the fold's first-word linear approximations, exactly;
* Theorem J: one to four Feistel steps (J4–J6);
* Theorem K: no round maps a hyperplane, a plane or a line onto one of the same kind.  The
  hyperplane and plane cases need the repaired XOR's slice facts at 521 bits (`slices_key521`)
  and the exceptional-line check at this prime (`excOK_521`), both proved here.

None of this depends on the tier's round count or round keys: the statements hold for every
round of the shape `key521 rk s`.
-/
import MonsterHash.M521
import MonsterHash.ShapeThreeSteps
import MonsterHash.ShapeLineFixed

namespace MonsterHash.Tier521
open MonsterHash MonsterHash.Fold MonsterHash.Round MonsterHash.Shortcut MonsterHash.TwoRounds
  MonsterHash.RightPairs MonsterHash.CrossMix MonsterHash.ThroughXM MonsterHash.TheoremG
  MonsterHash.Instances MonsterHash.Shape

set_option exponentiation.threshold 1024

instance modulus521 : Modulus P521 := modulus_of_prime P521_prime P521_mod4 (by decide)

/-! ## The 521-bit port of v0.8's round -/

/-- The repaired XOR at 521 bits. -/
def xorR521 (X : Nat) (b : Fin P521) : Fin P521 := Fin.ofNat P521 (xorRepair P521 X b.val)

theorem xorR521_invol (X : Nat) (hX : X < 2 ^ 521) (b : Fin P521) :
    xorR521 X (xorR521 X b) = b := by
  have hb : b.val < 2 ^ 521 - 1 := b.isLt
  have hlt : xorRepair P521 X b.val < P521 := xorRepair_lt (k := 521) hX hb
  unfold xorR521
  rw [Fin.val_ofNat, Nat.mod_eq_of_lt hlt, xorRepair_involutive (k := 521) hX hb, ofNat_val]

theorem mod_P521_lt (n : Nat) : n % P521 < 2 ^ 521 := by
  have h : n % P521 < P521 := Nat.mod_lt n (by decide)
  have h2 : P521 < 2 ^ 521 := by decide
  omega

/-- v0.8's round carried over to p = 2^521 − 1: the SL(2) matrix that v0.8 reads from round
key `rk`, rotation by `s` bits (multiplication by `2^s`, `rotl_mul`), and the repaired XOR at
521 bits with v0.8's masks `744·d` and `168·b'`. -/
def key521 (rk s : Nat) : Key P521 where
  M := action rk
  ra := Fin.ofNat P521 (2 ^ s)
  rd := Fin.ofNat P521 (2 ^ (521 - s))
  xb := fun d b => xorR521 ((d.val * 744) % P521) b
  xd := fun b d => xorR521 ((b.val * 168) % P521) d

/-- Every such key is valid, whatever the round key and rotation amount. -/
theorem key521_valid (rk s : Nat) (hs : s ≤ 521) : (key521 rk s).Valid where
  det := det_action rk
  m01 := action_m01_ne_zero (by decide) rk
  rot := by
    show Fin.ofNat P521 (2 ^ s) * Fin.ofNat P521 (2 ^ (521 - s)) = 1
    rw [← ofNat_mul, ← Nat.pow_add, show s + (521 - s) = 521 by omega]
    decide +kernel
  xb_invol := fun _ b => xorR521_invol _ (mod_P521_lt _) b
  xd_invol := fun _ d => xorR521_invol _ (mod_P521_lt _) d

/-- The 521-bit rotation by `s` is multiplication by `2^s` (Theorem A3 at 521 bits). -/
theorem rotl521_mul (x s : Nat) (hx : x < 2 ^ 521) (hs : s ≤ 521) :
    Fin.ofNat P521 (rotl 521 x s) = Fin.ofNat P521 x * Fin.ofNat P521 (2 ^ s) :=
  rotl_mul 521 (by decide) x s hx hs

/-! ## Theorems A–I -/

/-- **Theorem A at 2^521 − 1.** The 521-bit round is a bijection for every key. -/
theorem m521_round_bijective (rk s : Nat) (hs : s ≤ 521) :
    (∀ x y : St P521, round (key521 rk s) x = round (key521 rk s) y → x = y) ∧
      ∀ y : St P521, ∃ x, round (key521 rk s) x = y :=
  ⟨fun _ _ h => round_injective (key521_valid rk s hs) h,
   fun y => round_surjective (key521_valid rk s hs) y⟩

/-- **Theorem B at 2^521 − 1**: the fold's maximum differential probability is exactly 1/p,
reached only at mirror pairs; every other pair has at most 6 solutions. -/
theorem m521_fold_differential {a b a' b' : Fin P521} (hab : ¬(a = 0 ∧ b = 0))
    (L : List (Fin P521 × Fin P521)) (hL : L.Nodup) (hsol : ∀ z ∈ L, Sol a b a' b' z) :
    L.length ≤ P521 ∧ (L.length = P521 → Mirror a b a' b') ∧
      (¬Mirror a b a' b' → L.length ≤ 6) :=
  max_differential P521_good (by decide +kernel) hab L hL hsol

/-- **Theorem C at 2^521 − 1**, for every key whose matrix has determinant 1. -/
theorem m521_shortcut (K : Key P521) (hdet : K.M.det = 1) (α w d₁ : Fin P521)
    (hw : 4 * w * w = α * α - 2) :
    let S := sl2Step K.M.adj (T0 α w d₁)
    round K (add S (dIn K α)) = dx (round K S) (outA K α) (outC α) :=
  shortcut K hdet α w d₁ hw

/-- **Theorem D at 2^521 − 1.** -/
theorem m521_two_rounds_noncopies (K₁ K₂ : Key P521) (hK₁ : K₁.Lin) (hK₂ : K₂.Lin)
    (S S' : St P521) (hne : S ≠ S')
    (h1 : xorFree (feistel4 (sl2Step K₁.M S)) (feistel4 (sl2Step K₁.M S')))
    (h2 : xorFree (feistel4 (sl2Step K₂.M (round K₁ S))) (feistel4 (sl2Step K₂.M (round K₁ S')))) :
    2 ≤ nonCopies (sl2Step K₂.M (round K₁ S)) (sl2Step K₂.M (round K₁ S')) :=
  two_rounds_noncopies K₁ K₂ hK₁ hK₂ S S' hne h1 h2

/-- **Theorem E at 2^521 − 1.** -/
theorem m521_two_round_right_pairs (K₁ K₂ : Key P521) (hK₁ : K₁.Valid) (hK₂ : K₂.Lin)
    (Δ Δ₂ : St P521) (hΔ : Δ ≠ ⟨0, 0, 0, 0⟩) (e₀ e₁ e₂ e₃ : Fin P521 × Fin P521) :
    AtMost (TwoRoundRP K₁ K₂ Δ Δ₂ e₀ e₁ e₂ e₃) 36 :=
  two_round_right_pairs K₁ K₂ hK₁ hK₂ Δ Δ₂ hΔ e₀ e₁ e₂ e₃

/-- **Theorem F at 2^521 − 1.** -/
theorem m521_twin_round_bound (K : Key P521) (hK : K.Lin) (α : Fin P521) (hα : α ≠ 0)
    (e₄ : Fin P521 × Fin P521) :
    AtMost (fun S => FollowsXM (twin α) e₄ (sl2Step K.M S)) 4 :=
  twin_round_bound K hK α hα e₄

theorem m521_two_round_cost (K₁ K₂ : Key P521) (hK₁ : K₁.Valid) (hK₂ : K₂.Lin) (S S' : St P521)
    (hne : S ≠ S') :
    7 ≤ roundCost (sl2Step K₁.M S) (sl2Step K₁.M S') +
      roundCost (sl2Step K₂.M (round K₁ S)) (sl2Step K₂.M (round K₁ S')) :=
  two_round_cost K₁ K₂ hK₁ hK₂ S S' hne

/-- **Theorem G at 2^521 − 1.** Every two-round trail has at most 1536 right pairs among the
p⁴ ≈ 2²⁰⁸⁴ states. -/
theorem m521_two_round_bound (K₁ K₂ : Key P521) (hK₁ : K₁.Valid) (hK₂ : K₂.Lin) (Δ : St P521)
    (hΔ : Δ ≠ ⟨0, 0, 0, 0⟩) (τ₁ τ₂ : Trail P521) (e₄ e₄' : Fin P521 × Fin P521) :
    AtMost (TwoRoundTrail K₁ K₂ Δ τ₁ e₄ τ₂ e₄') 1536 :=
  two_round_bound K₁ K₂ hK₁ hK₂ Δ hΔ τ₁ τ₂ e₄ e₄'

/-- **Theorem H at 2^521 − 1**: every output of the fold has at most 6 preimages. -/
theorem m521_fold_preimages (o : Fin P521 × Fin P521) :
    AtMost (fun z : Fin P521 × Fin P521 => bsFold z.1 z.2 = o) 6 :=
  Preimage.preimages_le_six P521_good o

/-- **Theorem I1 at 2^521 − 1**: one value `2p − 1` times, every other value `p − 1` times. -/
theorem m521_first_word {w : Fin P521} (hw : w ≠ 0) (u₁ u₂ : Fin P521) :
    (AtMost (fun z => LinearFold.approx w u₁ u₂ z = LinearFold.c0 w u₁ u₂) (2 * P521 - 1) ∧
      ∃ L : List (Fin P521 × Fin P521), L.Nodup ∧ L.length = 2 * P521 - 1 ∧
        ∀ z ∈ L, LinearFold.approx w u₁ u₂ z = LinearFold.c0 w u₁ u₂) ∧
    ∀ t, t ≠ LinearFold.c0 w u₁ u₂ →
      (AtMost (fun z => LinearFold.approx w u₁ u₂ z = t) (P521 - 1) ∧
        ∃ L : List (Fin P521 × Fin P521), L.Nodup ∧ L.length = P521 - 1 ∧
          ∀ z ∈ L, LinearFold.approx w u₁ u₂ z = t) :=
  LinearFold.first_word_exact P521_prime (by decide +kernel) hw u₁ u₂

/-! ## Theorem J: Feistel steps -/

/-- **Theorem J4 at 2^521 − 1.**  Two Feistel steps keep no line and no hyperplane. -/
theorem m521_two_steps (r u s w h η : St P521) (c e : Fin P521) :
    (NZ u → ¬∀ t, ∃ τ, feistelRound (feistelRound (ln r u t)) = ln s w τ) ∧
    (NZ h → NZ η → ¬∀ x, dot h x = c → dot η (feistelRound (feistelRound x)) = e) :=
  ⟨fun hu H => two_steps_no_line hu H, fun hh hη H => two_steps_no_hyperplane hh hη H⟩

/-- **Theorem J5 at 2^521 − 1.**  Three Feistel steps keep no line, no plane and no hyperplane. -/
theorem m521_three_steps :
    (∀ {r u s w : St P521}, NZ u →
      ¬∀ t, ∃ τ, feistelRound (feistelRound (feistelRound (ln r u t))) = ln s w τ) ∧
    (∀ {r u v η ζ : St P521} {e₁ e₂ : Fin P521}, Indep u v → Indep η ζ →
      ¬∀ s t, dot η (feistelRound (feistelRound (feistelRound (pl r u v s t)))) = e₁ ∧
        dot ζ (feistelRound (feistelRound (feistelRound (pl r u v s t)))) = e₂) ∧
    (∀ {h η : St P521} {c e : Fin P521}, NZ h → NZ η →
      ¬∀ x, dot h x = c → dot η (feistelRound (feistelRound (feistelRound x))) = e) :=
  ⟨fun hu H => three_steps_no_line (by decide) hu H,
   fun huv hηζ H => three_steps_no_plane (by decide) huv hηζ H,
   fun hh hη H => three_steps_no_hyperplane (by decide) hh hη H⟩

/-- **Theorem J6 at 2^521 − 1.**  Four Feistel steps keep no line and no hyperplane. -/
theorem m521_four_steps :
    (∀ {r u s w : St P521}, NZ u → ¬∀ t, ∃ τ, feistel4 (ln r u t) = ln s w τ) ∧
    (∀ {h η : St P521} {c e : Fin P521}, NZ h → NZ η →
      ¬∀ x, dot h x = c → dot η (feistel4 x) = e) :=
  ⟨fun hu H => four_steps_no_line (by decide) hu H,
   fun hh hη H => four_steps_no_hyperplane (by decide) hh hη H⟩

/-! ## Theorem K: whole rounds -/

/-- The repaired XOR's slice facts at 521 bits: x ⊕ x = 0, x ⊕ 0 = x and 0 ⊕ X = X. -/
theorem slices_key521 (rk s : Nat) : Slices (key521 rk s) where
  xd_self b := by
    show xorR521 ((b.val * 168) % P521) (b * 168) = 0
    have hv : (b * 168 : Fin P521).val = (b.val * 168) % P521 := by
      rw [Fin.val_mul]; rfl
    simp only [xorR521, xorRepair, hv, Nat.xor_self,
      show ¬((0 : Nat) = P521) by decide, ite_false]
    rfl
  xb_zero_mask b := by
    show xorR521 (((0 : Fin P521).val * 744) % P521) b = b
    have hb : b.val ≠ P521 := Nat.ne_of_lt b.isLt
    simp only [xorR521, xorRepair, Fin.val_zero, Nat.zero_mul, Nat.zero_mod,
      Nat.xor_zero, hb, ite_false, ofNat_val]
  xd_zero_mask d := by
    show xorR521 (((0 : Fin P521).val * 168) % P521) d = d
    have hd : d.val ≠ P521 := Nat.ne_of_lt d.isLt
    simp only [xorR521, xorRepair, Fin.val_zero, Nat.zero_mul, Nat.zero_mod,
      Nat.xor_zero, hd, ite_false, ofNat_val]
  xb_zero d := by
    show xorR521 ((d.val * 744) % P521) 0 = d * 744
    have hX : (d.val * 744) % P521 ≠ P521 := Nat.ne_of_lt (Nat.mod_lt _ (by decide))
    simp only [xorR521, xorRepair, Fin.val_zero, Nat.zero_xor, hX, ite_false]
    apply Fin.ext
    rw [Fin.val_ofNat, Fin.val_mul, Nat.mod_mod]
    rfl

/-- The exceptional lines of Theorem K lie in no plane at 2^521 − 1. -/
theorem excOK_521 : ExcOK P521 := by
  intro a₀ d₀ hd hE η₁ η₂ e₁ e₂ hη h
  obtain ⟨-, hv⟩ := hE
  have hs : sgn (-1 : Fin P521) = 1 := by decide
  have key : Fin.ofNat P521 (absHalf a₀) = mid P521 - 1 - d₀ := by
    rw [ofNat_absHalf]
    have hm := two_mid (p := P521)
    simp only [v3, sig, hs, ctr_def] at hv ⊢
    grind
  have hval : (Fin.ofNat P521 (absHalf a₀)).val = absHalf a₀ :=
    val_ofNat_lt (by have := absHalf_le a₀; have : P521 / 2 < P521 := by decide
                     omega)
  rcases hd with rfl | hd
  · have hm1 : (mid P521 - 1 - 0 : Fin P521).val = P521 / 2 - 1 := by decide
    have ha : absHalf a₀ = P521 / 2 - 1 := by rw [← hval, key, hm1]
    have hcases : a₀ = 1 ∨ a₀ = -2 := by
      have hlt := a₀.isLt
      have ho := p_odd (p := P521)
      unfold absHalf at ha
      split at ha
      · right; apply Fin.ext
        have : (-2 : Fin P521).val = P521 - 2 := by decide
        rw [this]; omega
      · left; apply Fin.ext
        have : (1 : Fin P521).val = 1 := by decide
        rw [this]; omega
    rcases hcases with rfl | rfl
    · exact plane_kill hη (P₀ := feistel4Inv ⟨1, -1, mid P521 - 6, 0⟩)
        (P₁ := feistel4Inv ⟨1, -1, mid P521 - 5, 0⟩) (P₂ := feistel4Inv ⟨1, -1, mid P521 - 4, 0⟩)
        (P₃ := feistel4Inv ⟨1, -1, mid P521 + 4, 0⟩) (by decide +kernel) (by decide +kernel)
        (h _) (h _) (h _) (h _)
    · exact plane_kill hη (P₀ := feistel4Inv ⟨-2, -1, mid P521 - 6, 0⟩)
        (P₁ := feistel4Inv ⟨-2, -1, mid P521 - 5, 0⟩) (P₂ := feistel4Inv ⟨-2, -1, mid P521 - 4, 0⟩)
        (P₃ := feistel4Inv ⟨-2, -1, mid P521, 0⟩) (by decide +kernel) (by decide +kernel)
        (h _) (h _) (h _) (h _)
  · have hinv : (744 : Fin P521) * 1706972536457208060848994150309217399455437541030257393465021155845867592645922539842303136454797167568279324741161234861381139489176853636191122626150921469 = 1 := by decide
    have hd0 : d₀ = -1706972536457208060848994150309217399455437541030257393465021155845867592645922539842303136454797167568279324741161234861381139489176853636191122626150921469 := by
      calc d₀ = d₀ * ((744 : Fin P521) * 1706972536457208060848994150309217399455437541030257393465021155845867592645922539842303136454797167568279324741161234861381139489176853636191122626150921469) := by rw [hinv]; grind
        _ = (d₀ * 744) * 1706972536457208060848994150309217399455437541030257393465021155845867592645922539842303136454797167568279324741161234861381139489176853636191122626150921469 := by grind
        _ = -1706972536457208060848994150309217399455437541030257393465021155845867592645922539842303136454797167568279324741161234861381139489176853636191122626150921469 := by rw [hd]; grind
    subst hd0
    have hR : (mid P521 - 1 - -1706972536457208060848994150309217399455437541030257393465021155845867592645922539842303136454797167568279324741161234861381139489176853636191122626150921469 : Fin P521).val = 5139371366522512918339944549849914008090155191101910098162252885438639184344750565903582956785524445056927480436901663879942133489035175542478136771708450043 := by decide
    rw [key, hR] at hval
    have := absHalf_le a₀
    have : P521 / 2 < 5139371366522512918339944549849914008090155191101910098162252885438639184344750565903582956785524445056927480436901663879942133489035175542478136771708450043 := by decide
    omega

/-- **Theorem K at 2^521 − 1, hyperplanes.**  No round `key521 rk s` maps a hyperplane onto a
hyperplane. -/
theorem m521_round_no_hyperplane (rk sh : Nat) (hsh : sh ≤ 521) {η lam : St P521}
    {e κ : Fin P521} (hη : NZ η) (hlam : NZ lam)
    (h : ∀ x, dot lam (round (key521 rk sh) x) = κ → dot η x = e) : False :=
  round_no_hyperplane (by decide) (key521_valid rk sh hsh) (slices_key521 _ _) hη hlam h

/-- **Theorem K at 2^521 − 1, planes.** -/
theorem m521_round_no_plane (rk sh : Nat) (hsh : sh ≤ 521) {w₀ w₁ w₂ : St P521}
    (hw : Indep w₁ w₂) {η₁ η₂ : St P521} (hη : Indep η₁ η₂) {e₁ e₂ : Fin P521}
    (h : ∀ x, (∃ s t, round (key521 rk sh) x = pl w₀ w₁ w₂ s t) → dot η₁ x = e₁ ∧
      dot η₂ x = e₂) : False :=
  round_no_plane (by decide) (key521_valid rk sh hsh) (slices_key521 _ _) excOK_521 hw hη h

/-- **Theorem K at 2^521 − 1, lines.**  Needs nothing about the XOR. -/
theorem m521_round_no_line (rk sh : Nat) (hsh : sh ≤ 521) {x₀ u w₀ w₁ : St P521} (hu : NZ u)
    (h : ∀ t, ∃ s, round (key521 rk sh) (ln x₀ u t) = ln w₀ w₁ s) : False :=
  round_no_line_all (by decide) (key521_valid rk sh hsh).toLin hu h

end MonsterHash.Tier521
