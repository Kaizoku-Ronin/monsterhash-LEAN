/-
Glue for Theorem G: what a trail's fold types give on its right pairs, phrased for the
counting framework (`Img`, `Fib`) on `P U := FollowsXM τ e₄ U ∧ B U`.

Fold `j` (counting from 0) reads `zs U (j+1)`: coordinates `2(j+1)` and `2(j+1)+1`.  The
cross-mix's own fold reads `(Y U 4, Y U 5)`: coordinates `9` and `11`.

Fold types: no difference (`N`), vertical mirror line (`X`: `(α,0) → (α,0)`),
horizontal mirror line (`Y`: `(0,β) → (0,β)`), or small (`S`, at most 6 inputs).
-/
import MonsterHash.Rules2

namespace MonsterHash.ThroughXM
open MonsterHash MonsterHash.Fold MonsterHash.Round MonsterHash.Shortcut MonsterHash.TwoRounds
  MonsterHash.RightPairs MonsterHash.CrossMix MonsterHash.Poly MonsterHash.Know MonsterHash.Rules

set_option linter.unusedSectionVars false

variable {p : Nat} [NeZero p] [Modulus p]
local notation "F" => Fin p

/-! ## Fold types -/

/-- Vertical mirror line: `(α, 0) → (α, 0)`, `α ≠ 0`. -/
def VLine (D : St p) (e : F × F) : Prop := D.d = 0 ∧ D.c ≠ 0 ∧ e.1 = D.c ∧ e.2 = 0

/-- The fold sees no difference (and so outputs none). -/
def NoDiff (D : St p) (e : F × F) : Prop := D.c = 0 ∧ D.d = 0 ∧ e.1 = 0 ∧ e.2 = 0

theorem fold_type {D : St p} {e : F × F} (hl : Live D e) :
    NoDiff D e ∨ VLine D e ∨ HLine D e ∨ Small D e := by
  by_cases hz : D.c = 0 ∧ D.d = 0
  · obtain ⟨h1, h2⟩ := hl hz.1 hz.2
    exact Or.inl ⟨hz.1, hz.2, h1, h2⟩
  · by_cases hm : Mirror D.c D.d e.1 e.2
    · rcases hm with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · exact Or.inr (Or.inl ⟨h1, fun h => hz ⟨h, h1⟩, h2, h3⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨h1, fun h => hz ⟨h1, h⟩, h2, h3⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨hz, hm⟩))

/-- The cross-mix's fold input difference `(β, γ) = (D₄.b, D₄.d)` and output `e₄`. -/
def XmS (τ : Trail p) (e₄ : F × F) : Prop :=
  ¬(τ.D₄.b = 0 ∧ τ.D₄.d = 0) ∧ ¬Mirror τ.D₄.b τ.D₄.d e₄.1 e₄.2
def XmX (τ : Trail p) (e₄ : F × F) : Prop := τ.D₄.d = 0 ∧ τ.D₄.b ≠ 0 ∧ e₄.1 = τ.D₄.b ∧ e₄.2 = 0
def XmY (τ : Trail p) (e₄ : F × F) : Prop := τ.D₄.b = 0 ∧ τ.D₄.d ≠ 0 ∧ e₄.1 = 0 ∧ e₄.2 = τ.D₄.d

theorem xm_type (τ : Trail p) (e₄ : F × F) (hact : ¬(τ.D₄.b = 0 ∧ τ.D₄.d = 0)) :
    XmS τ e₄ ∨ XmX τ e₄ ∨ XmY τ e₄ := by
  by_cases hm : Mirror τ.D₄.b τ.D₄.d e₄.1 e₄.2
  · rcases hm with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact Or.inr (Or.inl ⟨h1, fun h => hact ⟨h, h1⟩, h2, h3⟩)
    · exact Or.inr (Or.inr ⟨h1, fun h => hact ⟨h1, h⟩, h2, h3⟩)
  · exact Or.inl ⟨hact, hm⟩

/-- A small fold whose input difference lies on an axis has an output the mirror line
cannot produce: otherwise its first equation forces the mirror line, whose output is the
mirror pair. -/
theorem small_axis {a b a' b' : F} {z : F × F} (hs : ¬(a = 0 ∧ b = 0) ∧ ¬Mirror a b a' b')
    (hz : Sol a b a' b' z) : (a = 0 → a' ≠ 0) ∧ (b = 0 → a' ≠ a) := by
  constructor
  · intro ha ha'
    rw [ha, ha'] at hz
    rw [ha, ha'] at hs
    have hb : b ≠ 0 := fun h => hs.1 ⟨rfl, h⟩
    have e := sol_E1 hz
    have h0 : b * (2 * ctr z.2 + b) = 0 := by grind
    have h1 := (Modulus.good (p := p)).cancel hb h0
    have hline : 2 * z.2 + b + 1 = 0 := by
      have hm := (Modulus.good (p := p)).two_mul_half
      unfold ctr at h1; grind
    have hm := (mirror_y_iff (Modulus.good (p := p)) hb z).2 hline
    have e2 := hz.2
    have e2' := hm.2
    apply hs.2
    right
    refine ⟨rfl, rfl, ?_⟩
    have : (0 : F) + 0 = 0 := by grind
    grind
  · intro hb ha'
    rw [hb, ha'] at hz
    rw [hb, ha'] at hs
    have ha : a ≠ 0 := fun h => hs.1 ⟨h, rfl⟩
    have e := sol_E1 hz
    have h0 : a * (2 * ctr z.1 + a) = 0 := by grind
    have h1 := (Modulus.good (p := p)).cancel ha h0
    have hline : 2 * z.1 + a + 1 = 0 := by
      have hm := (Modulus.good (p := p)).two_mul_half
      unfold ctr at h1; grind
    have hm := (mirror_x_iff (Modulus.good (p := p)) ha z).2 hline
    apply hs.2
    left
    refine ⟨rfl, rfl, ?_⟩
    have e2 := hz.2
    have e2' := hm.2
    grind

/-! ## Each fold's input lies on its solution set -/

section
variable {τ : Trail p} {e₄ : Fin p × Fin p} {U : St p}

theorem sol0 (h : FollowsXM τ e₄ U) : Sol τ.Δ.c τ.Δ.d τ.e₀.1 τ.e₀.2 (W U 2, W U 3) :=
  h.1.sols.1
theorem sol1 (h : FollowsXM τ e₄ U) : Sol τ.D₁.c τ.D₁.d τ.e₁.1 τ.e₁.2 (W U 4, W U 5) :=
  h.1.sols.2.1
theorem sol2 (h : FollowsXM τ e₄ U) : Sol τ.D₂.c τ.D₂.d τ.e₂.1 τ.e₂.2 (W U 6, W U 7) :=
  h.1.sols.2.2.1
theorem sol3 (h : FollowsXM τ e₄ U) : Sol τ.D₃.c τ.D₃.d τ.e₃.1 τ.e₃.2 (W U 8, W U 9) :=
  h.1.sols.2.2.2

theorem solX (h : FollowsXM τ e₄ U) : Sol τ.D₄.b τ.D₄.d e₄.1 e₄.2 (W U 9, W U 11) := by
  obtain ⟨hf, hx⟩ := h
  obtain ⟨_, _, _, k4⟩ := hf.chain
  rw [k4] at hx
  have := sol_xm (feistel4 U) τ.D₄
  rw [hx] at this
  exact this

end

/-! ## Pins and lines, on `P U = FollowsXM τ e₄ U ∧ B U` -/

section
variable {τ : Trail p} {e₄ : Fin p × Fin p} {B : St p → Prop} {S : List Nat} {c : Nat}

theorem pinSol {P : St p → Prop} {a b a' b' : F} {n₁ n₂ : Nat} (hI : Img P S c)
    (hs : ¬(a = 0 ∧ b = 0) ∧ ¬Mirror a b a' b') (hP : ∀ U, P U → Sol a b a' b' (W U n₁, W U n₂)) :
    Img P (n₁ :: n₂ :: S) (c * 6) :=
  img_cons2 hI (fun L hL hsol => nonmirror_le_six (Modulus.good (p := p)) hs.1 hs.2 L hL hsol) hP

theorem pin0 (hI : Img (fun U => FollowsXM τ e₄ U ∧ B U) S c) (h : Small τ.Δ τ.e₀) :
    Img (fun U => FollowsXM τ e₄ U ∧ B U) (2 :: 3 :: S) (c * 6) := pinSol hI h (fun _ hU => sol0 hU.1)
theorem pin1 (hI : Img (fun U => FollowsXM τ e₄ U ∧ B U) S c) (h : Small τ.D₁ τ.e₁) :
    Img (fun U => FollowsXM τ e₄ U ∧ B U) (4 :: 5 :: S) (c * 6) := pinSol hI h (fun _ hU => sol1 hU.1)
theorem pin2 (hI : Img (fun U => FollowsXM τ e₄ U ∧ B U) S c) (h : Small τ.D₂ τ.e₂) :
    Img (fun U => FollowsXM τ e₄ U ∧ B U) (6 :: 7 :: S) (c * 6) := pinSol hI h (fun _ hU => sol2 hU.1)
theorem pin3 (hI : Img (fun U => FollowsXM τ e₄ U ∧ B U) S c) (h : Small τ.D₃ τ.e₃) :
    Img (fun U => FollowsXM τ e₄ U ∧ B U) (8 :: 9 :: S) (c * 6) := pinSol hI h (fun _ hU => sol3 hU.1)
theorem pinXS (hI : Img (fun U => FollowsXM τ e₄ U ∧ B U) S c) (h : XmS τ e₄) :
    Img (fun U => FollowsXM τ e₄ U ∧ B U) (9 :: 11 :: S) (c * 6) := pinSol hI h (fun _ hU => solX hU.1)

/-- On a vertical mirror line the first input coordinate is constant and `≠ m`. -/
theorem vline_of {P : St p → Prop} {a b a' b' : F} {n₁ n₂ : Nat} (hb : b = 0) (ha : a ≠ 0)
    (h1 : a' = a) (h2 : b' = 0) (hP : ∀ U, P U → Sol a b a' b' (W U n₁, W U n₂)) :
    (∀ U U', P U → P U' → W U n₁ = W U' n₁) ∧ (∀ U, P U → ctr (W U n₁) ≠ 0) := by
  rw [hb, h1, h2] at hP
  have hl : ∀ U, P U → 2 * W U n₁ + a + 1 = 0 := fun U hU => (mirror_x_iff (Modulus.good (p := p)) ha _).1 (hP U hU)
  refine ⟨fun U U' hU hU' => (Modulus.good (p := p)).eq_of_two_mul (by have := hl U hU; have := hl U' hU'; grind),
    fun U hU => ctr_ne_zero_of_root ha (hl U hU)⟩

/-- On a horizontal mirror line the second input coordinate is constant and `≠ m`. -/
theorem hline_of {P : St p → Prop} {a b a' b' : F} {n₁ n₂ : Nat} (ha : a = 0) (hb : b ≠ 0)
    (h1 : a' = 0) (h2 : b' = b) (hP : ∀ U, P U → Sol a b a' b' (W U n₁, W U n₂)) :
    (∀ U U', P U → P U' → W U n₂ = W U' n₂) ∧ (∀ U, P U → ctr (W U n₂) ≠ 0) := by
  rw [ha, h1, h2] at hP
  have hl : ∀ U, P U → 2 * W U n₂ + b + 1 = 0 := fun U hU => (mirror_y_iff (Modulus.good (p := p)) hb _).1 (hP U hU)
  refine ⟨fun U U' hU hU' => (Modulus.good (p := p)).eq_of_two_mul (by have := hl U hU; have := hl U' hU'; grind),
    fun U hU => ctr_ne_zero_of_root hb (hl U hU)⟩

theorem lineX0 (h : VLine τ.Δ τ.e₀) : Fib (fun U => FollowsXM τ e₄ U ∧ B U) S 2 1 :=
  const 2 (vline_of h.1 h.2.1 h.2.2.1 h.2.2.2 (fun _ hU => sol0 hU.1)).1
theorem lineX1 (h : VLine τ.D₁ τ.e₁) : Fib (fun U => FollowsXM τ e₄ U ∧ B U) S 4 1 :=
  const 4 (vline_of h.1 h.2.1 h.2.2.1 h.2.2.2 (fun _ hU => sol1 hU.1)).1
theorem lineX2 (h : VLine τ.D₂ τ.e₂) : Fib (fun U => FollowsXM τ e₄ U ∧ B U) S 6 1 :=
  const 6 (vline_of h.1 h.2.1 h.2.2.1 h.2.2.2 (fun _ hU => sol2 hU.1)).1
theorem lineX3 (h : VLine τ.D₃ τ.e₃) : Fib (fun U => FollowsXM τ e₄ U ∧ B U) S 8 1 :=
  const 8 (vline_of h.1 h.2.1 h.2.2.1 h.2.2.2 (fun _ hU => sol3 hU.1)).1

theorem lineY0 (h : HLine τ.Δ τ.e₀) : Fib (fun U => FollowsXM τ e₄ U ∧ B U) S 3 1 :=
  const 3 (hline_of h.1 h.2.1 h.2.2.1 h.2.2.2 (fun _ hU => sol0 hU.1)).1
theorem lineY1 (h : HLine τ.D₁ τ.e₁) : Fib (fun U => FollowsXM τ e₄ U ∧ B U) S 5 1 :=
  const 5 (hline_of h.1 h.2.1 h.2.2.1 h.2.2.2 (fun _ hU => sol1 hU.1)).1
theorem lineY2 (h : HLine τ.D₂ τ.e₂) : Fib (fun U => FollowsXM τ e₄ U ∧ B U) S 7 1 :=
  const 7 (hline_of h.1 h.2.1 h.2.2.1 h.2.2.2 (fun _ hU => sol2 hU.1)).1
theorem lineY3 (h : HLine τ.D₃ τ.e₃) : Fib (fun U => FollowsXM τ e₄ U ∧ B U) S 9 1 :=
  const 9 (hline_of h.1 h.2.1 h.2.2.1 h.2.2.2 (fun _ hU => sol3 hU.1)).1

theorem lineXX (h : XmX τ e₄) : Fib (fun U => FollowsXM τ e₄ U ∧ B U) S 9 1 :=
  const 9 (vline_of h.1 h.2.1 h.2.2.1 h.2.2.2 (fun _ hU => solX hU.1)).1
theorem lineXY (h : XmY τ e₄) : Fib (fun U => FollowsXM τ e₄ U ∧ B U) S 11 1 :=
  const 11 (hline_of h.1 h.2.1 h.2.2.1 h.2.2.2 (fun _ hU => solX hU.1)).1

theorem nzY0 (h : HLine τ.Δ τ.e₀) : ∀ U, FollowsXM τ e₄ U ∧ B U → ctr (Y U 1) ≠ 0 :=
  (hline_of h.1 h.2.1 h.2.2.1 h.2.2.2 (fun U (hU : FollowsXM τ e₄ U ∧ B U) => sol0 hU.1)).2
theorem nzY1 (h : HLine τ.D₁ τ.e₁) : ∀ U, FollowsXM τ e₄ U ∧ B U → ctr (Y U 2) ≠ 0 :=
  (hline_of h.1 h.2.1 h.2.2.1 h.2.2.2 (fun U (hU : FollowsXM τ e₄ U ∧ B U) => sol1 hU.1)).2
theorem nzY2 (h : HLine τ.D₂ τ.e₂) : ∀ U, FollowsXM τ e₄ U ∧ B U → ctr (Y U 3) ≠ 0 :=
  (hline_of h.1 h.2.1 h.2.2.1 h.2.2.2 (fun U (hU : FollowsXM τ e₄ U ∧ B U) => sol2 hU.1)).2
theorem nzY3 (h : HLine τ.D₃ τ.e₃) : ∀ U, FollowsXM τ e₄ U ∧ B U → ctr (Y U 4) ≠ 0 :=
  (hline_of h.1 h.2.1 h.2.2.1 h.2.2.2 (fun U (hU : FollowsXM τ e₄ U ∧ B U) => sol3 hU.1)).2
theorem nzXX (h : XmX τ e₄) : ∀ U, FollowsXM τ e₄ U ∧ B U → ctr (Y U 4) ≠ 0 :=
  (vline_of h.1 h.2.1 h.2.2.1 h.2.2.2 (fun U (hU : FollowsXM τ e₄ U ∧ B U) => solX hU.1)).2

theorem nzBR : ∀ U, FollowsXM τ e₄ U ∧ ctr (Y U 4) ≠ 0 → ctr (Y U 4) ≠ 0 := fun _ h => h.2
theorem mBR : ∀ U, FollowsXM τ e₄ U ∧ ctr (Y U 4) = 0 → ctr (Y U 4) = 0 := fun _ h => h.2

/-- Fold 0 and the cross-mix's fold on horizontal lines with the same difference: the
two lines are the same, so `y₀ = y₄`. -/
theorem eq15 (h0 : HLine τ.Δ τ.e₀) (hx : XmY τ e₄) (heq : τ.Δ.d = τ.D₄.d) :
    ∀ U, FollowsXM τ e₄ U ∧ B U → Y U 1 = Y U 5 := by
  intro U hU
  have l0 := (mirror_y_iff (Modulus.good (p := p)) h0.2.1 _).1
    (by have := sol0 hU.1; rw [h0.1, h0.2.2.1, h0.2.2.2] at this; exact this)
  have l4 := (mirror_y_iff (Modulus.good (p := p)) hx.2.1 _).1
    (by have := solX hU.1; rw [hx.1, hx.2.2.1, hx.2.2.2] at this; exact this)
  simp only at l0 l4
  have e0 : W U 3 = Y U 1 := rfl
  have e4 : W U 11 = Y U 5 := rfl
  rw [e0] at l0
  rw [e4] at l4
  apply (Modulus.good (p := p)).eq_of_two_mul
  rw [heq] at l0
  grind

end

/-- Split on a decidable condition: the two parts' bounds add. -/
theorem AtMost.split {α : Type} {P : α → Prop} (Q : α → Prop) {a b : Nat}
    (h1 : AtMost (fun x => P x ∧ Q x) a) (h2 : AtMost (fun x => P x ∧ ¬Q x) b) :
    AtMost P (a + b) := by
  classical
  intro L hL hall
  rw [length_split L (fun x => decide (Q x))]
  have e1 := h1 (L.filter (fun x => decide (Q x))) (hL.sublist List.filter_sublist) (by
    intro x hx; rw [List.mem_filter] at hx; exact ⟨hall x hx.1, of_decide_eq_true hx.2⟩)
  have e2 := h2 (L.filter (fun x => !decide (Q x))) (hL.sublist List.filter_sublist) (by
    intro x hx; rw [List.mem_filter] at hx; exact ⟨hall x hx.1, by simpa using hx.2⟩)
  omega

theorem AtMost.of_and_true {α : Type} {P : α → Prop} {a : Nat}
    (h : AtMost (fun x => P x ∧ True) a) : AtMost P a :=
  h.mono (fun x hx => ⟨hx, trivial⟩)

end MonsterHash.ThroughXM
