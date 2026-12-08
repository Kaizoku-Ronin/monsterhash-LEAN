/-
Theorem C: a computable shortcut through one full round of MonsterHash.

For every modulus satisfying `Modulus p` and every round key whose SL(2) matrix
has determinant 1, there is an input difference Δin and an output difference
Δout such that, for random states, `round(S + Δin) − round(S) = Δout` holds with
probability about 2/p³ (≈ 2⁻¹⁸² at p = 2^61 − 1), yet 2p explicit solutions S
can be written down in closed form.  Nothing is assumed about the XOR steps, so
this holds for the round as shipped too.  So the Feistel step's small differential probability is
not the cost of an attack: an attacker solves for the inputs instead of
sampling them.

The trail.  After the SL(2) step the pair differs by (α, 0, 0, 0).  In the
Feistel step, round 1 is inactive, and rounds 2–4 are mirror transitions
(Theorem B): each holds exactly when the fold's input lies on one line, a
*linear* condition.  The output difference (2α, 0, 3α, 0) has zero b- and
d-parts, so the cross-mix's fold and XORs see identical inputs on both sides
and the difference passes through affinely; the rotation multiplies it by 2^s.

The construction.  Choose d₁ freely and w with 4w² = α² − 2.  All conditions
then hold by construction (`T0` below).  With α = 3/2 and w = 1/4 no square
root is needed.  Distinct (w, d₁) give distinct states (`T0_injective`).

Everything here is about one round with a free choice of state ("free start").
It says nothing yet about two or more rounds.
-/
import MonsterHash.Round

namespace MonsterHash.Shortcut
open MonsterHash MonsterHash.Fold MonsterHash.Round

set_option linter.unusedSectionVars false

variable {p : Nat} [NeZero p] [Modulus p]
local notation "F" => Fin p

/-- Add an x-aligned difference `(v, 0, u, 0)` to a state. -/
def dx (s : St p) (v u : F) : St p := ⟨s.a + v, s.b, s.c + u, s.d⟩

/-- Coordinatewise sum of states (differences are modular, as in Python). -/
def add (s t : St p) : St p := ⟨s.a + t.a, s.b + t.b, s.c + t.c, s.d + t.d⟩

/-! ## The mirror transition (from Theorem B) -/

theorem fold_shift (c d u : F) (h : u = 0 ∨ 2 * c + u + 1 = 0) :
    (bsFold (c + u) d).1 = (bsFold c d).1 + u ∧ (bsFold (c + u) d).2 = (bsFold c d).2 := by
  by_cases hu : u = 0
  · subst hu
    have : c + 0 = c := by grind
    rw [this]
    constructor <;> grind
  · have hc : 2 * c + u + 1 = 0 := h.resolve_left hu
    have hs := (mirror_x_iff (Modulus.good (p := p)) hu (c, d)).2 hc
    unfold Sol at hs
    have hd : d + 0 = d := by grind
    simp only [hd] at hs
    constructor <;> grind

/-! ## Each piece of the round, on x-aligned differences -/

theorem feistelRound_dx (s : St p) (v u u' w' : F) (hu' : u' = u) (hw' : w' = v + u)
    (h : u = 0 ∨ 2 * s.c + u + 1 = 0) :
    feistelRound (dx s v u) = dx (feistelRound s) u' w' := by
  obtain ⟨h1, h2⟩ := fold_shift s.c s.d u h
  apply St.ext' <;> simp only [feistelRound, dx, h1, h2] <;> grind

/-- The Feistel trail: round 1 inactive, rounds 2–4 mirror transitions. -/
theorem feistel4_trail (T : St p) (α : F)
    (h2 : 2 * (feistelRound T).c + α + 1 = 0)
    (h3 : 2 * (feistelRound (feistelRound T)).c + α + 1 = 0)
    (h4 : 2 * (feistelRound (feistelRound (feistelRound T))).c + 2 * α + 1 = 0) :
    feistel4 (dx T α 0) = dx (feistel4 T) (2 * α) (3 * α) := by
  unfold feistel4
  rw [feistelRound_dx T α 0 0 α rfl (by grind) (Or.inl rfl),
    feistelRound_dx _ 0 α α α rfl (by grind) (Or.inr h2),
    feistelRound_dx _ α α α (2 * α) rfl (by grind) (Or.inr h3),
    feistelRound_dx _ α (2 * α) (2 * α) (3 * α) rfl (by grind) (Or.inr (by grind))]

/-- The cross-mix passes an x-aligned difference through affinely, whatever its
XOR steps: they see the same `b` and `d` on both sides. -/
theorem crossMix_dx (K : Key p) (s : St p) (v u : F) :
    crossMix K (dx s v u) = dx (crossMix K s) (v + u * 196883) (u + (v + u * 196883) * 143) := by
  apply St.ext' <;> simp only [crossMix, dx] <;> grind

theorem rotStep_dx (K : Key p) (s : St p) (v u : F) :
    rotStep K (dx s v u) = dx (rotStep K s) (v * K.ra) u := by
  apply St.ext' <;> simp only [rotStep, dx] <;> grind

theorem sl2Step_add (M : Mat p) (s t : St p) :
    sl2Step M (add s t) = add (sl2Step M s) (sl2Step M t) := by
  apply St.ext' <;> simp only [sl2Step, add] <;> grind

theorem add_alpha (T : St p) (α : F) : add T ⟨α, 0, 0, 0⟩ = dx T α 0 := by
  apply St.ext' <;> simp only [add, dx] <;> grind

/-! ## The full round -/

/-- The input difference: `(α, 0, 0, 0)` pulled back through the SL(2) step. -/
def dIn (K : Key p) (α : F) : St p := sl2Step K.M.adj ⟨α, 0, 0, 0⟩

/-- The output difference's two nonzero coordinates. -/
def outA (K : Key p) (α : F) : F := (2 * α + 3 * α * 196883) * K.ra
def outC (α : F) : F := 3 * α + (2 * α + 3 * α * 196883) * 143

theorem round_trail (K : Key p) (hdet : K.M.det = 1) (T : St p) (α : F)
    (h2 : 2 * (feistelRound T).c + α + 1 = 0)
    (h3 : 2 * (feistelRound (feistelRound T)).c + α + 1 = 0)
    (h4 : 2 * (feistelRound (feistelRound (feistelRound T))).c + 2 * α + 1 = 0) :
    round K (add (sl2Step K.M.adj T) (dIn K α)) =
      dx (round K (sl2Step K.M.adj T)) (outA K α) (outC α) := by
  unfold round dIn
  rw [sl2Step_add, sl2_right_inv _ hdet, sl2_right_inv _ hdet,
    add_alpha, feistel4_trail T α h2 h3 h4, crossMix_dx, rotStep_dx]
  unfold outA outC
  congr 1 <;> grind

/-! ## The closed-form solutions -/

/-- `m = p // 2` as an element of `𝔽_p`. -/
def half : F := Fin.ofNat p (p / 2)

/-- The Feistel-step input, from free parameters `d₁` and `w` (with `4w² = α² − 2`). -/
def T0 (α w d₁ : F) : St p :=
  let c₁ := root α
  let c₀ := root α - (bsFold c₁ d₁).1
  let d₀ := (half + w) - (bsFold c₁ d₁).2
  ⟨c₁ - (bsFold c₀ d₀).1, d₁ - (bsFold c₀ d₀).2, c₀, d₀⟩

theorem T1_eq (α w d₁ : F) :
    feistelRound (T0 α w d₁) =
      ⟨root α - (bsFold (root α) d₁).1, (half + w) - (bsFold (root α) d₁).2, root α, d₁⟩ := by
  apply St.ext' <;> simp only [feistelRound, T0] <;> grind

theorem T2_eq (α w d₁ : F) :
    feistelRound (feistelRound (T0 α w d₁)) = ⟨root α, d₁, root α, half + w⟩ := by
  rw [T1_eq]
  apply St.ext' <;> simp only [feistelRound] <;> grind

theorem two_root_eq (c : F) : 2 * root c + c + 1 = 0 := (two_root (Modulus.good (p := p)) c (root c)).2 rfl

/-- **Theorem C.** For every key `K` whose matrix has determinant 1, every `α`,
every `w` with `4w² = α² − 2` and every `d₁`, the state `S = sl2⁻¹(T0 α w d₁)` and
its partner `S + Δin` satisfy `round(S + Δin) = round(S) + (outA, 0, outC, 0)`.
The XOR steps play no part, so this holds for the round as shipped too. -/
theorem shortcut (K : Key p) (hdet : K.M.det = 1) (α w d₁ : F) (hw : 4 * w * w = α * α - 2) :
    let S := sl2Step K.M.adj (T0 α w d₁)
    round K (add S (dIn K α)) = dx (round K S) (outA K α) (outC α) := by
  intro S
  have hr := two_root_eq α
  have hm : 2 * half = -1 := (Modulus.good (p := p)).two_mul_half
  have h2 : 2 * (feistelRound (T0 α w d₁)).c + α + 1 = 0 := by rw [T1_eq]; exact hr
  have h3 : 2 * (feistelRound (feistelRound (T0 α w d₁))).c + α + 1 = 0 := by
    rw [T2_eq]; exact hr
  have h4 : 2 * (feistelRound (feistelRound (feistelRound (T0 α w d₁)))).c + 2 * α + 1 = 0 := by
    rw [T2_eq]
    simp only [feistelRound]
    rw [bsFold_fst]
    have hctr : ctr (half + w) = w := by unfold ctr half; grind
    have hctr2 : ctr (root α) = root α - half := by unfold ctr half; rfl
    rw [hctr, hctr2]
    have hi : (2 : F) * Fin.ofNat p ((p + 1) / 2) = 1 := (Modulus.good (p := p)).two_mul_inv2
    have hE : 2 * (2 * (root α + ((root α - half) * (root α - half) - w * w + root α)) +
        2 * α + 1) = 0 := by grind
    have := (Modulus.good (p := p)).cancel (Modulus.good (p := p)).two_ne_zero hE
    exact this
  exact round_trail K hdet _ α h2 h3 h4

/-- Distinct parameters give distinct solutions: `(w, d₁) ↦ T0` is injective,
so each usable `α` yields `2p` right pairs (two `w`'s when `α² ≠ 2`). -/
theorem T0_injective {α w w' d₁ d₁' : F} (h : T0 α w d₁ = T0 α w' d₁') : w = w' ∧ d₁ = d₁' := by
  have h1 := congrArg (fun s => (feistelRound s).d) h
  have h2 := congrArg (fun s => (feistelRound (feistelRound s)).d) h
  rw [T1_eq, T1_eq] at h1
  rw [T2_eq, T2_eq] at h2
  simp only at h1 h2
  exact ⟨by grind, h1⟩

/-- With `α = 3/2` and `w = 1/4` the condition holds: no square root needed. -/
theorem three_halves_ok :
    let i2 : F := Fin.ofNat p ((p + 1) / 2)
    4 * (i2 * i2) * (i2 * i2) = (3 * i2) * (3 * i2) - 2 := by
  intro i2
  have hi : (2 : F) * i2 = 1 := (Modulus.good (p := p)).two_mul_inv2
  grind

end MonsterHash.Shortcut
