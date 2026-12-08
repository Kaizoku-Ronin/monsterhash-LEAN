/-
Theorem E: two rounds, counted.

Theorem D shows that a two-round trail which keeps differences out of the
cross-mix XORs forces at least two of the second round's four folds to change
the difference they see.  Here that equation count becomes a count of solutions.

* `feistel_bound` — a Feistel step whose input difference has the shape the
  second round always sees, `(A·v, G·v)` with `v = (m00, m01)` the top row of
  the SL(2) matrix (`m01 ≠ 0`, Theorem D) and `(A, G) ≠ 0`, and whose output is
  XOR-free: for every choice of the four fold output differences, at most 36
  states `U` follow the trail.

* `two_round_right_pairs` — **Theorem E.**  For any valid first key, any second
  key with a sound linear part, any nonzero input difference and any two-round
  trail whose cross-mix XORs see no difference, at most 36 of the p⁴ starting
  states follow it (p⁴ ≈ 2²⁴⁴ at p = 2^61 − 1).  Compare Theorem C: one
  round, 2p right pairs.

The proof.  Fix the trail.  Each fold's solutions are a set from Theorem B:
at most 6 points ("small"), a mirror line, or everything (no difference).
The trail's linear algebra (`pattern`) leaves only three shapes:
  (a) two adjacent small folds — the pair of their inputs fixes the state: ≤ 6·6;
  (b) small, horizontal mirror line, small — the fold is injective along a
      horizontal line (`fold_row_inj`), so the two small inputs fix the middle
      one: ≤ 6·6;
  (c) small, horizontal line, horizontal line — the first input and the side of
      m fix the second (`fold_snd_side_inj`): ≤ 6·2.
Counting uses duplicate-free lists, as in Theorem B.
-/
import MonsterHash.TwoRounds

namespace MonsterHash.RightPairs
open MonsterHash MonsterHash.Fold MonsterHash.Round MonsterHash.Shortcut MonsterHash.TwoRounds

set_option linter.unusedSectionVars false

variable {p : Nat} [NeZero p] [Modulus p]
local notation "F" => Fin p

/-! ## Counting with duplicate-free lists -/

/-- At most `n` distinct values satisfy `P`. -/
def AtMost {α : Type} (P : α → Prop) (n : Nat) : Prop :=
  ∀ l : List α, l.Nodup → (∀ x ∈ l, P x) → l.length ≤ n

theorem nodup_map_of_inj {α β : Type} (f : α → β) : ∀ (l : List α), l.Nodup →
    (∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) → (l.map f).Nodup
  | [], _, _ => by simp
  | x :: t, hl, hf => by
    rw [List.nodup_cons] at hl
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, nodup_map_of_inj f t hl.2
      (fun a ha b hb h => hf a (by simp [ha]) b (by simp [hb]) h)⟩
    intro hm
    rw [List.mem_map] at hm
    obtain ⟨y, hy, hxy⟩ := hm
    have := hf y (by simp [hy]) x (by simp) hxy
    exact hl.1 (this ▸ hy)

theorem AtMost.mono {α : Type} {P Q : α → Prop} {n : Nat} (h : AtMost Q n)
    (hPQ : ∀ x, P x → Q x) : AtMost P n :=
  fun l hl hall => h l hl (fun x hx => hPQ x (hall x hx))

theorem AtMost.le {α : Type} {P : α → Prop} {m n : Nat} (h : AtMost P m) (hmn : m ≤ n) :
    AtMost P n :=
  fun l hl hall => Nat.le_trans (h l hl hall) hmn

/-- Pull a bound back along a map that is injective on `P`. -/
theorem AtMost.of_inj {α β : Type} {P : α → Prop} {Q : β → Prop} {n : Nat} (f : α → β)
    (hQ : AtMost Q n) (hPQ : ∀ x, P x → Q (f x))
    (hinj : ∀ x y, P x → P y → f x = f y → x = y) : AtMost P n := by
  intro l hl hall
  have h := hQ (l.map f)
    (nodup_map_of_inj f l hl (fun x hx y hy e => hinj x y (hall x hx) (hall y hy) e))
    (by intro z hz; rw [List.mem_map] at hz; obtain ⟨x, hx, rfl⟩ := hz; exact hPQ x (hall x hx))
  rwa [List.length_map] at h

/-- Removing one admissible value lowers the bound by one. -/
theorem AtMost.erase {β : Type} {Q : β → Prop} {n : Nat} (h : AtMost Q (n + 1)) {u : β}
    (hu : Q u) : AtMost (fun y => Q y ∧ y ≠ u) n := by
  intro l hl hall
  have hnot : u ∉ l := fun hm => (hall u hm).2 rfl
  have := h (u :: l) (List.nodup_cons.2 ⟨hnot, hl⟩)
    (by intro y hy; rw [List.mem_cons] at hy; rcases hy with rfl | hy; exact hu; exact (hall y hy).1)
  simp only [List.length_cons] at this
  omega

theorem AtMost.zero_not {β : Type} {Q : β → Prop} (h : AtMost Q 0) (u : β) : ¬Q u := by
  intro hu
  have := h [u] (by simp) (by simpa using hu)
  simp at this

/-- The induction behind `AtMost.fiber`, on the number of admissible values. -/
theorem AtMost.fiber_aux {α β : Type} [DecidableEq β] (g : α → β) :
    ∀ (a b : Nat) (P : α → Prop) (Q : β → Prop), AtMost Q a → (∀ x, P x → Q (g x)) →
    (∀ y, AtMost (fun x => P x ∧ g x = y) b) → AtMost P (a * b) := by
  intro a
  induction a with
  | zero =>
    intro b P Q hQ hPQ _ l _ hall
    match l with
    | [] => simp
    | x :: _ => exact absurd (hPQ x (hall x (by simp))) (hQ.zero_not _)
  | succ a ih =>
    intro b P Q hQ hPQ hfib l hl hall
    match l with
    | [] => simp
    | x :: t =>
      have hy : Q (g x) := hPQ x (hall x (by simp))
      rw [length_split (x :: t) (fun z => decide (g z = g x))]
      have h1 : ((x :: t).filter (fun z => decide (g z = g x))).length ≤ b := by
        apply hfib (g x)
        · exact hl.sublist List.filter_sublist
        · intro z hz
          rw [List.mem_filter] at hz
          exact ⟨hall z hz.1, of_decide_eq_true hz.2⟩
      have h2 : ((x :: t).filter (fun z => !decide (g z = g x))).length ≤ a * b := by
        apply ih b (fun z => P z ∧ g z ≠ g x) (fun w => Q w ∧ w ≠ g x) (hQ.erase hy)
        · intro z hz; exact ⟨hPQ z hz.1, hz.2⟩
        · intro w; exact (hfib w).mono (fun z hz => ⟨hz.1.1, hz.2⟩)
        · exact hl.sublist List.filter_sublist
        · intro z hz
          rw [List.mem_filter] at hz
          refine ⟨hall z hz.1, ?_⟩
          simpa using hz.2
      rw [Nat.succ_mul]
      omega

/-- **Fiber counting.** If `g` sends `P` into a set of at most `a` values and each
fiber of `g` on `P` has at most `b` points, then `P` has at most `a * b`. -/
theorem AtMost.fiber {α β : Type} [DecidableEq β] {P : α → Prop} {Q : β → Prop} {a b : Nat}
    (g : α → β) (hQ : AtMost Q a) (hPQ : ∀ x, P x → Q (g x))
    (hfib : ∀ y, AtMost (fun x => P x ∧ g x = y) b) : AtMost P (a * b) :=
  AtMost.fiber_aux g a b P Q hQ hPQ hfib

/-- **Pair counting.** If `x ↦ (f x, g x)` is injective on `P`, with `f x` in a set
of at most `a` values and `g x` in a set of at most `b`, then `P` has at most `a * b`. -/
theorem AtMost.pair {α β γ : Type} [DecidableEq β] {P : α → Prop} {Q : β → Prop}
    {R : γ → Prop} {a b : Nat} (f : α → β) (g : α → γ) (hQ : AtMost Q a) (hR : AtMost R b)
    (hP : ∀ x, P x → Q (f x) ∧ R (g x))
    (hinj : ∀ x y, P x → P y → f x = f y → g x = g y → x = y) : AtMost P (a * b) := by
  apply AtMost.fiber f hQ (fun x hx => (hP x hx).1)
  intro u
  apply AtMost.of_inj g hR (fun x hx => (hP x hx.1).2)
  intro x y hx hy e
  exact hinj x y hx.1 hy.1 (hx.2.trans hy.2.symm) e

/-! ## The fold along a horizontal line -/

theorem sgn_ne_zero (x : F) : sgn x ≠ 0 := by
  rcases sgn_cases x with h | h <;> rw [h]
  · exact Modulus.one_ne_zero
  · exact Modulus.neg_one_ne_zero

/-- On a horizontal line `y = y₀` with `y₀ ≠ m`, equal second coordinates force
`|x - m| = |x' - m|` (as signed values). -/
theorem sgn_ctr_eq {x x' y : F} (hy : ctr y ≠ 0) (h : (bsFold x y).2 = (bsFold x' y).2) :
    sgn x * ctr x = sgn x' * ctr x' := by
  rw [bsFold_snd, bsFold_snd] at h
  have e : (2 * ctr y * sgn y) * (sgn x * ctr x - sgn x' * ctr x') = 0 := by grind
  have hk : 2 * ctr y * sgn y ≠ 0 := by
    intro h0
    rcases (Modulus.good (p := p)).dom _ _ h0 with h1 | h1
    · rcases (Modulus.good (p := p)).dom _ _ h1 with h2 | h2
      · exact (Modulus.good (p := p)).two_ne_zero h2
      · exact hy h2
    · exact sgn_ne_zero y h1
  have := (Modulus.good (p := p)).cancel hk e
  grind

/-- **The fold is injective along every horizontal line `y = y₀`, `y₀ ≠ m`.**
The first coordinate can only collide on `x + x' = -2`, the second only on
`x + x' = -1` (reflection in `m`). -/
theorem fold_row_inj {x x' y : F} (hy : ctr y ≠ 0) (h : bsFold x y = bsFold x' y) : x = x' := by
  have e5 := sgn_ctr_eq hy (congrArg Prod.snd h)
  have h1 := congrArg Prod.fst h
  rw [bsFold_fst, bsFold_fst] at h1
  have hxx : x - x' = ctr x - ctr x' := by unfold ctr; grind
  apply ctr_inj
  rcases sgn_cases x with hx | hx <;> rcases sgn_cases x' with hx' | hx' <;> rw [hx, hx'] at e5
  all_goals
    generalize ctr x = u at *
    generalize ctr x' = u' at *
    generalize ctr y = v at *
    have e1 : (u - u') * (u + u' + 1) = 0 := by grind
    grind

/-- Along a horizontal line, the second coordinate and the side of `m` fix the point. -/
theorem fold_snd_side_inj {x x' y : F} (hy : ctr y ≠ 0) (hs : sgn x = sgn x')
    (h : (bsFold x y).2 = (bsFold x' y).2) : x = x' := by
  have e5 := sgn_ctr_eq hy h
  rw [hs] at e5
  apply ctr_inj
  have hsq := sgn_mul_self x'
  have : sgn x' * (sgn x' * ctr x) = sgn x' * (sgn x' * ctr x') := by rw [e5]
  grind

/-- A horizontal mirror line `2y + β + 1 = 0` with `β ≠ 0` never passes through `y = m`. -/
theorem ctr_ne_zero_of_root {y β : F} (hβ : β ≠ 0) (h : 2 * y + β + 1 = 0) : ctr y ≠ 0 := by
  intro h0
  have hm := (Modulus.good (p := p)).two_mul_half
  unfold ctr at h0
  apply hβ
  have : y = Fin.ofNat p (p / 2) := by grind
  rw [this] at h
  grind

/-! ## Trails through one Feistel step -/

/-- The fold inside `feistelRound s` reads `(s.c, s.d)`. -/
def fin (s : St p) : F × F := (s.c, s.d)

/-- The fold's output difference on the pair `(s, s')`. -/
def outDiff (s s' : St p) : F × F :=
  ((bsFold s'.c s'.d).1 - (bsFold s.c s.d).1, (bsFold s'.c s'.d).2 - (bsFold s.c s.d).2)

/-- The state difference after one Feistel round whose fold outputs difference `e`. -/
def next (D : St p) (e : F × F) : St p := ⟨D.c, D.d, D.a + e.1, D.b + e.2⟩

theorem feistelRound_add (s D : St p) :
    feistelRound (add s D) = add (feistelRound s) (next D (outDiff s (add s D))) := by
  apply St.ext' <;> simp only [feistelRound, add, next, outDiff] <;> grind

theorem sol_outDiff (s D : St p) :
    Sol D.c D.d (outDiff s (add s D)).1 (outDiff s (add s D)).2 (fin s) := by
  unfold Sol outDiff fin add
  exact ⟨rfl, rfl⟩

/-- A trail through one Feistel step: its input difference and the four fold
output differences.  Every other difference is determined by these. -/
structure Trail (p : Nat) where
  Δ : St p
  e₀ : Fin p × Fin p
  e₁ : Fin p × Fin p
  e₂ : Fin p × Fin p
  e₃ : Fin p × Fin p

namespace Trail
/-- The state difference after Feistel round `j`; fold `j` sees `(Dⱼ.c, Dⱼ.d)`. -/
def D₁ (τ : Trail p) : St p := next τ.Δ τ.e₀
def D₂ (τ : Trail p) : St p := next τ.D₁ τ.e₁
def D₃ (τ : Trail p) : St p := next τ.D₂ τ.e₂
def D₄ (τ : Trail p) : St p := next τ.D₃ τ.e₃
end Trail

/-- `U` is a right pair for `τ`: the pair `(U, U + Δ)` shows the trail's four
fold output differences. -/
def Follows (τ : Trail p) (U : St p) : Prop :=
  outDiff U (add U τ.Δ) = τ.e₀ ∧
  outDiff (feistelRound U) (feistelRound (add U τ.Δ)) = τ.e₁ ∧
  outDiff (feistelRound (feistelRound U)) (feistelRound (feistelRound (add U τ.Δ))) = τ.e₂ ∧
  outDiff (feistelRound (feistelRound (feistelRound U)))
    (feistelRound (feistelRound (feistelRound (add U τ.Δ)))) = τ.e₃

theorem Follows.chain {τ : Trail p} {U : St p} (h : Follows τ U) :
    feistelRound (add U τ.Δ) = add (feistelRound U) τ.D₁ ∧
    feistelRound (feistelRound (add U τ.Δ)) = add (feistelRound (feistelRound U)) τ.D₂ ∧
    feistelRound (feistelRound (feistelRound (add U τ.Δ))) =
      add (feistelRound (feistelRound (feistelRound U))) τ.D₃ ∧
    feistel4 (add U τ.Δ) = add (feistel4 U) τ.D₄ := by
  obtain ⟨h0, h1, h2, h3⟩ := h
  have k1 : feistelRound (add U τ.Δ) = add (feistelRound U) τ.D₁ := by
    rw [feistelRound_add, h0]; rfl
  rw [k1] at h1 h2 h3
  have k2 : feistelRound (add (feistelRound U) τ.D₁) =
      add (feistelRound (feistelRound U)) τ.D₂ := by
    rw [feistelRound_add, h1]; rfl
  rw [k2] at h2 h3
  have k3 : feistelRound (add (feistelRound (feistelRound U)) τ.D₂) =
      add (feistelRound (feistelRound (feistelRound U))) τ.D₃ := by
    rw [feistelRound_add, h2]; rfl
  rw [k3] at h3
  have k4 : feistelRound (add (feistelRound (feistelRound (feistelRound U))) τ.D₃) =
      add (feistel4 U) τ.D₄ := by
    rw [feistelRound_add, h3]; rfl
  refine ⟨k1, by rw [k1, k2], by rw [k1, k2, k3], ?_⟩
  unfold feistel4
  rw [k1, k2, k3, k4]
  rfl

/-- A right pair puts each fold's input on that fold's solution set (Theorem B). -/
theorem Follows.sols {τ : Trail p} {U : St p} (h : Follows τ U) :
    Sol τ.Δ.c τ.Δ.d τ.e₀.1 τ.e₀.2 (fin U) ∧
    Sol τ.D₁.c τ.D₁.d τ.e₁.1 τ.e₁.2 (fin (feistelRound U)) ∧
    Sol τ.D₂.c τ.D₂.d τ.e₂.1 τ.e₂.2 (fin (feistelRound (feistelRound U))) ∧
    Sol τ.D₃.c τ.D₃.d τ.e₃.1 τ.e₃.2 (fin (feistelRound (feistelRound (feistelRound U)))) := by
  obtain ⟨k1, k2, k3, _⟩ := h.chain
  obtain ⟨h0, h1, h2, h3⟩ := h
  rw [k1] at h1
  rw [k2] at h2
  rw [k3] at h3
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := sol_outDiff U τ.Δ; rw [h0] at this; exact this
  · have := sol_outDiff (feistelRound U) τ.D₁; rw [h1] at this; exact this
  · have := sol_outDiff (feistelRound (feistelRound U)) τ.D₂; rw [h2] at this; exact this
  · have := sol_outDiff (feistelRound (feistelRound (feistelRound U))) τ.D₃
    rw [h3] at this; exact this

/-- An XOR-free right pair makes the trail's output difference XOR-free. -/
theorem Follows.xor {τ : Trail p} {U : St p} (h : Follows τ U)
    (hx : xorFree (feistel4 U) (feistel4 (add U τ.Δ))) : τ.D₄.b = 0 ∧ τ.D₄.d = 0 := by
  obtain ⟨_, _, _, k4⟩ := h.chain
  rw [k4] at hx
  obtain ⟨hb, hd⟩ := hx
  simp only [add] at hb hd
  constructor <;> grind

/-! ## What a fold can do on a trail -/

/-- The fold copies its input difference. -/
def Copy (D : St p) (e : F × F) : Prop := e.1 = D.c ∧ e.2 = D.d

/-- At most 6 solutions (Theorem B): an active fold off the mirror pairs. -/
def Small (D : St p) (e : F × F) : Prop := ¬(D.c = 0 ∧ D.d = 0) ∧ ¬Mirror D.c D.d e.1 e.2

/-- A horizontal mirror line: `(0, β) → (0, β)`, `β ≠ 0`. -/
def HLine (D : St p) (e : F × F) : Prop := D.c = 0 ∧ D.d ≠ 0 ∧ e.1 = 0 ∧ e.2 = D.d

/-- A fold that sees no difference outputs none. -/
def Live (D : St p) (e : F × F) : Prop := D.c = 0 → D.d = 0 → e.1 = 0 ∧ e.2 = 0

theorem live_of_sol {a b a' b' : F} {z : F × F} (h : Sol a b a' b' z) :
    a = 0 → b = 0 → a' = 0 ∧ b' = 0 := by
  intro ha hb
  subst ha hb
  obtain ⟨h1, h2⟩ := h
  have e1 : z.1 + 0 = z.1 := by grind
  have e2 : z.2 + 0 = z.2 := by grind
  rw [e1, e2] at h1 h2
  constructor <;> grind

theorem copy_of_zero {D : St p} {e : F × F} (hl : Live D e) (hc : D.c = 0) (hd : D.d = 0) :
    Copy D e := by
  obtain ⟨u1, u2⟩ := hl hc hd
  exact ⟨by rw [u1, hc], by rw [u2, hd]⟩

theorem small_of_not_copy {D : St p} {e : F × F} (hl : Live D e) (hc : ¬Copy D e) : Small D e := by
  refine ⟨fun ⟨h1, h2⟩ => hc (copy_of_zero hl h1 h2), fun hm => hc ?_⟩
  rcases hm with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · exact ⟨h2, by rw [h3, h1]⟩
  · exact ⟨by rw [h2, h1], h3⟩

theorem small_or_hline {D : St p} {e : F × F} (hc : Copy D e) (hd : D.d ≠ 0) :
    Small D e ∨ HLine D e := by
  by_cases h0 : D.c = 0
  · right; exact ⟨h0, hd, by rw [hc.1, h0], hc.2⟩
  · left
    refine ⟨fun h => h0 h.1, ?_⟩
    rintro (⟨h1, _, _⟩ | ⟨h1, _, _⟩)
    · exact hd h1
    · exact h0 h1

theorem Small.atMost {D : St p} {e : F × F} (h : Small D e) : AtMost (Sol D.c D.d e.1 e.2) 6 :=
  fun L hL hsol => nonmirror_le_six (Modulus.good (p := p)) h.1 h.2 L hL hsol

theorem HLine.line {D : St p} {e : F × F} (h : HLine D e) {z : F × F}
    (hz : Sol D.c D.d e.1 e.2 z) : 2 * z.2 + D.d + 1 = 0 := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  rw [h1, h3, h4] at hz
  exact (mirror_y_iff (Modulus.good (p := p)) h2 z).1 hz

/-! ## The trail's linear algebra: only three shapes survive -/

/-- **Pattern lemma.**  For the second round's input difference `(A·v, G·v)`
(`v = (m00, m01)`, `m01 ≠ 0`, `(A, G) ≠ 0`) and an XOR-free output, every trail
has two adjacent small folds, or small–line–small, or small–line–line. -/
theorem pattern (τ : Trail p) (m00 m01 A G : F) (hm : m01 ≠ 0) (hAG : ¬(A = 0 ∧ G = 0))
    (hΔ : τ.Δ = ⟨A * m00, A * m01, G * m00, G * m01⟩)
    (l0 : Live τ.Δ τ.e₀) (l1 : Live τ.D₁ τ.e₁) (l2 : Live τ.D₂ τ.e₂) (l3 : Live τ.D₃ τ.e₃)
    (hx1 : τ.D₄.b = 0) (hx2 : τ.D₄.d = 0) :
    (Small τ.Δ τ.e₀ ∧ Small τ.D₁ τ.e₁) ∨ (Small τ.D₁ τ.e₁ ∧ Small τ.D₂ τ.e₂) ∨
    (Small τ.D₂ τ.e₂ ∧ Small τ.D₃ τ.e₃) ∨
    (Small τ.Δ τ.e₀ ∧ HLine τ.D₁ τ.e₁ ∧ Small τ.D₂ τ.e₂) ∨
    (Small τ.D₁ τ.e₁ ∧ HLine τ.D₂ τ.e₂ ∧ Small τ.D₃ τ.e₃) ∨
    (Small τ.Δ τ.e₀ ∧ HLine τ.D₁ τ.e₁ ∧ HLine τ.D₂ τ.e₂) := by
  -- the fold input differences, explicitly
  have d0c : τ.Δ.c = G * m00 := by rw [hΔ]
  have d0d : τ.Δ.d = G * m01 := by rw [hΔ]
  have d1c : τ.D₁.c = A * m00 + τ.e₀.1 := by simp only [Trail.D₁, next, hΔ]
  have d1d : τ.D₁.d = A * m01 + τ.e₀.2 := by simp only [Trail.D₁, next, hΔ]
  have d2c : τ.D₂.c = G * m00 + τ.e₁.1 := by simp only [Trail.D₂, Trail.D₁, next, hΔ]
  have d2d : τ.D₂.d = G * m01 + τ.e₁.2 := by simp only [Trail.D₂, Trail.D₁, next, hΔ]
  have d3c : τ.D₃.c = τ.D₁.c + τ.e₂.1 := by simp only [Trail.D₃, Trail.D₂, next]
  have d3d : τ.D₃.d = τ.D₁.d + τ.e₂.2 := by simp only [Trail.D₃, Trail.D₂, next]
  -- XOR-free output: no b- or d-difference after the fourth fold
  have x1 : τ.D₃.d = 0 := hx1
  have x2 : τ.D₂.d + τ.e₃.2 = 0 := hx2
  have cancel : ∀ u : F, m01 * u = 0 → u = 0 := fun u h => (Modulus.good (p := p)).cancel hm h
  have nz : ∀ u : F, u ≠ 0 → m01 * u ≠ 0 := by
    intro u hu h
    rcases (Modulus.good (p := p)).dom _ _ h with h | h
    · exact hm h
    · exact hu h
  -- an active fold 0 forces G ≠ 0
  have hG : ¬Copy τ.Δ τ.e₀ → G ≠ 0 := by
    intro c0 hG0
    apply c0
    exact copy_of_zero l0 (by rw [d0c, hG0]; grind) (by rw [d0d, hG0]; grind)
  by_cases c0 : Copy τ.Δ τ.e₀ <;> by_cases c1 : Copy τ.D₁ τ.e₁ <;>
    by_cases c2 : Copy τ.D₂ τ.e₂ <;> by_cases c3 : Copy τ.D₃ τ.e₃
  -- TTTT: all four copy — then A = G = 0
  · exfalso
    obtain ⟨c0a, c0b⟩ := c0
    obtain ⟨c1a, c1b⟩ := c1
    obtain ⟨c2a, c2b⟩ := c2
    obtain ⟨c3a, c3b⟩ := c3
    have f1 := cancel (2 * A + 3 * G) (by grind)
    have f2 := cancel (A + 2 * G) (by grind)
    exact hAG ⟨by grind, by grind⟩
  -- TTTF: only fold 3 active — then it sees no difference
  · exfalso
    obtain ⟨c0a, c0b⟩ := c0
    obtain ⟨c1a, c1b⟩ := c1
    obtain ⟨c2a, c2b⟩ := c2
    have f := cancel (2 * A + 3 * G) (by grind)
    exact c3 (copy_of_zero l3 (by grind) x1)
  -- TTFT: only fold 2 active
  · exfalso
    obtain ⟨c0a, c0b⟩ := c0
    obtain ⟨c1a, c1b⟩ := c1
    obtain ⟨c3a, c3b⟩ := c3
    have f := cancel (A + 2 * G) (by grind)
    exact c2 (copy_of_zero l2 (by grind) (by grind))
  -- TTFF: folds 2, 3 active and adjacent
  · exact Or.inr (Or.inr (Or.inl ⟨small_of_not_copy l2 c2, small_of_not_copy l3 c3⟩))
  -- TFTT: only fold 1 active
  · exfalso
    obtain ⟨c0a, c0b⟩ := c0
    obtain ⟨c2a, c2b⟩ := c2
    obtain ⟨c3a, c3b⟩ := c3
    have f := cancel (A + G) (by grind)
    exact c1 (copy_of_zero l1 (by grind) (by grind))
  -- TFTF: folds 1, 3 active; fold 2 copies a difference with nonzero y-part
  · have s1 := small_of_not_copy l1 c1
    have s3 := small_of_not_copy l3 c3
    obtain ⟨c0a, c0b⟩ := c0
    have hAG' : A + G ≠ 0 := by
      intro h
      exact c1 (copy_of_zero l1 (by grind) (by grind))
    have hy : τ.D₂.d ≠ 0 := by
      intro h
      apply nz _ hAG'
      have c2b := c2.2
      grind
    rcases small_or_hline c2 hy with s2 | h2
    · exact Or.inr (Or.inl ⟨s1, s2⟩)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨s1, h2, s3⟩))))
  -- TFFT, TFFF: folds 1, 2 active
  · exact Or.inr (Or.inl ⟨small_of_not_copy l1 c1, small_of_not_copy l2 c2⟩)
  · exact Or.inr (Or.inl ⟨small_of_not_copy l1 c1, small_of_not_copy l2 c2⟩)
  -- FTTT: only fold 0 active
  · exfalso
    obtain ⟨c1a, c1b⟩ := c1
    obtain ⟨c2a, c2b⟩ := c2
    obtain ⟨c3a, c3b⟩ := c3
    have f := cancel G (by grind)
    exact hG c0 f
  -- FTTF: folds 0, 3 active; folds 1, 2 copy differences with nonzero y-parts
  · have s0 := small_of_not_copy l0 c0
    have s3 := small_of_not_copy l3 c3
    have hG0 := nz _ (hG c0)
    have hy1 : τ.D₁.d ≠ 0 := by
      intro h
      apply hG0
      have c1b := c1.2
      have c2b := c2.2
      grind
    have hy2 : τ.D₂.d ≠ 0 := by
      intro h
      apply hy1
      have c2b := c2.2
      grind
    rcases small_or_hline c1 hy1 with s1 | h1
    · exact Or.inl ⟨s0, s1⟩
    · rcases small_or_hline c2 hy2 with s2 | h2
      · exact Or.inr (Or.inr (Or.inl ⟨s2, s3⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨s0, h1, h2⟩))))
  -- FTFT: folds 0, 2 active; fold 1 copies a difference with nonzero y-part
  · have s0 := small_of_not_copy l0 c0
    have s2 := small_of_not_copy l2 c2
    have hG0 := nz _ (hG c0)
    have hy1 : τ.D₁.d ≠ 0 := by
      intro h
      apply hG0
      have c1b := c1.2
      have c3b := c3.2
      grind
    rcases small_or_hline c1 hy1 with s1 | h1
    · exact Or.inl ⟨s0, s1⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨s0, h1, s2⟩)))
  -- FTFF: folds 2, 3 active
  · exact Or.inr (Or.inr (Or.inl ⟨small_of_not_copy l2 c2, small_of_not_copy l3 c3⟩))
  -- FF??: folds 0, 1 active
  · exact Or.inl ⟨small_of_not_copy l0 c0, small_of_not_copy l1 c1⟩
  · exact Or.inl ⟨small_of_not_copy l0 c0, small_of_not_copy l1 c1⟩
  · exact Or.inl ⟨small_of_not_copy l0 c0, small_of_not_copy l1 c1⟩
  · exact Or.inl ⟨small_of_not_copy l0 c0, small_of_not_copy l1 c1⟩

/-! ## Counting each shape -/

/-- Two consecutive fold inputs fix the state. -/
theorem fr_pair_inj {s t : St p} (h0 : fin s = fin t)
    (h1 : fin (feistelRound s) = fin (feistelRound t)) : s = t := by
  simp only [fin, feistelRound, Prod.mk.injEq] at h0 h1
  obtain ⟨hc, hd⟩ := h0
  obtain ⟨ha, hb⟩ := h1
  rw [hc, hd] at ha hb
  apply St.ext' <;> grind

theorem fin_fr2 (s : St p) : fin (feistelRound (feistelRound s)) =
    (s.c + (bsFold (fin (feistelRound s)).1 (fin (feistelRound s)).2).1,
     s.d + (bsFold (fin (feistelRound s)).1 (fin (feistelRound s)).2).2) := rfl

/-- Small, line, small: the outer inputs fix the middle one. -/
theorem gap_inj {W W' : St p} {β : F} (hβ : β ≠ 0) (e1 : fin W = fin W')
    (e3 : fin (feistelRound (feistelRound W)) = fin (feistelRound (feistelRound W')))
    (l1 : 2 * (fin (feistelRound W)).2 + β + 1 = 0)
    (l1' : 2 * (fin (feistelRound W')).2 + β + 1 = 0) : W = W' := by
  apply fr_pair_inj e1
  have hy : (fin (feistelRound W)).2 = (fin (feistelRound W')).2 :=
    (Modulus.good (p := p)).eq_of_two_mul (by grind)
  have hz := ctr_ne_zero_of_root hβ l1
  rw [fin_fr2, fin_fr2] at e3
  have hc : W.c = W'.c := congrArg Prod.fst e1
  have hd : W.d = W'.d := congrArg Prod.snd e1
  generalize fin (feistelRound W) = z at *
  generalize fin (feistelRound W') = z' at *
  obtain ⟨z1, z2⟩ := z
  obtain ⟨z1', z2'⟩ := z'
  simp only [Prod.mk.injEq] at e3 hy hz ⊢
  subst hy
  obtain ⟨a3, b3⟩ := e3
  have hF : bsFold z1 z2 = bsFold z1' z2 := by
    apply Prod.ext
    · rw [hc] at a3; grind
    · rw [hd] at b3; grind
  exact ⟨fold_row_inj hz hF, rfl⟩

/-- Small, line, line: the first input and the side of `m` fix the second. -/
theorem hh_inj {U U' : St p} {β γ : F} (hβ : β ≠ 0) (e0 : fin U = fin U')
    (es : sgn (fin (feistelRound U)).1 = sgn (fin (feistelRound U')).1)
    (l1 : 2 * (fin (feistelRound U)).2 + β + 1 = 0)
    (l1' : 2 * (fin (feistelRound U')).2 + β + 1 = 0)
    (l2 : 2 * (fin (feistelRound (feistelRound U))).2 + γ + 1 = 0)
    (l2' : 2 * (fin (feistelRound (feistelRound U'))).2 + γ + 1 = 0) : U = U' := by
  apply fr_pair_inj e0
  have hy : (fin (feistelRound U)).2 = (fin (feistelRound U')).2 :=
    (Modulus.good (p := p)).eq_of_two_mul (by grind)
  have hz := ctr_ne_zero_of_root hβ l1
  have hy2 : (fin (feistelRound (feistelRound U))).2 = (fin (feistelRound (feistelRound U'))).2 :=
    (Modulus.good (p := p)).eq_of_two_mul (by grind)
  rw [fin_fr2, fin_fr2] at hy2
  have hd : U.d = U'.d := congrArg Prod.snd e0
  generalize fin (feistelRound U) = z at *
  generalize fin (feistelRound U') = z' at *
  obtain ⟨z1, z2⟩ := z
  obtain ⟨z1', z2'⟩ := z'
  simp only [Prod.mk.injEq] at hy hy2 es hz ⊢
  subst hy
  have hF : (bsFold z1 z2).2 = (bsFold z1' z2).2 := by rw [hd] at hy2; grind
  exact ⟨fold_snd_side_inj hz es hF, rfl⟩

theorem adj_bound {P : St p → Prop} (V : St p → St p) (hV : ∀ U U', V U = V U' → U = U')
    {a b a' b' c d c' d' : F} (h1 : AtMost (Sol a b a' b') 6) (h2 : AtMost (Sol c d c' d') 6)
    (hP : ∀ U, P U → Sol a b a' b' (fin (V U)) ∧ Sol c d c' d' (fin (feistelRound (V U)))) :
    AtMost P 36 :=
  AtMost.pair (fun U => fin (V U)) (fun U => fin (feistelRound (V U))) h1 h2 hP
    (fun U U' _ _ e1 e2 => hV U U' (fr_pair_inj e1 e2))

theorem gap_bound {P : St p → Prop} (V : St p → St p) (hV : ∀ U U', V U = V U' → U = U')
    {a b a' b' c d c' d' β : F} (hβ : β ≠ 0)
    (h1 : AtMost (Sol a b a' b') 6) (h3 : AtMost (Sol c d c' d') 6)
    (hP : ∀ U, P U → Sol a b a' b' (fin (V U)) ∧ 2 * (fin (feistelRound (V U))).2 + β + 1 = 0 ∧
      Sol c d c' d' (fin (feistelRound (feistelRound (V U))))) : AtMost P 36 :=
  AtMost.pair (fun U => fin (V U)) (fun U => fin (feistelRound (feistelRound (V U)))) h1 h3
    (fun U hU => ⟨(hP U hU).1, (hP U hU).2.2⟩)
    (fun U U' hU hU' e1 e3 => hV U U' (gap_inj hβ e1 e3 (hP U hU).2.1 (hP U' hU').2.1))

theorem sgn_atMost : AtMost (fun s : F => s = 1 ∨ s = -1) 2 := by
  intro l hl hall
  apply length_le_two hl
  intro x hx y hy z hz
  rcases hall x hx with rfl | rfl <;> rcases hall y hy with rfl | rfl <;>
    rcases hall z hz with rfl | rfl <;> simp

theorem hh_bound {P : St p → Prop} {a b a' b' β γ : F} (hβ : β ≠ 0)
    (h0 : AtMost (Sol a b a' b') 6)
    (hP : ∀ U, P U → Sol a b a' b' (fin U) ∧ 2 * (fin (feistelRound U)).2 + β + 1 = 0 ∧
      2 * (fin (feistelRound (feistelRound U))).2 + γ + 1 = 0) : AtMost P 12 :=
  AtMost.pair (fun U => fin U) (fun U => sgn (fin (feistelRound U)).1) h0 sgn_atMost
    (fun U hU => ⟨(hP U hU).1, sgn_cases _⟩)
    (fun U U' hU hU' e0 es => hh_inj hβ e0 es (hP U hU).2.1 (hP U' hU').2.1
      (hP U hU).2.2 (hP U' hU').2.2)

/-! ## The bound for one Feistel step -/

theorem fr_inj : ∀ U U' : St p, feistelRound U = feistelRound U' → U = U' :=
  fun _ _ h => feistelRound_inj h

theorem fr2_inj : ∀ U U' : St p, feistelRound (feistelRound U) = feistelRound (feistelRound U') →
    U = U' :=
  fun _ _ h => feistelRound_inj (feistelRound_inj h)

/-- **Theorem E, Feistel form.**  The second round's Feistel step always sees an
input difference `(A·v, G·v)`, `v = (m00, m01)`, `m01 ≠ 0`, `(A, G) ≠ 0`
(Theorem D).  For every choice of the four fold output differences, at most 36
states follow the trail with an XOR-free output. -/
theorem feistel_bound (m00 m01 A G : F) (hm : m01 ≠ 0) (hAG : ¬(A = 0 ∧ G = 0))
    (e₀ e₁ e₂ e₃ : F × F) :
    AtMost (fun U => Follows ⟨⟨A * m00, A * m01, G * m00, G * m01⟩, e₀, e₁, e₂, e₃⟩ U ∧
      xorFree (feistel4 U) (feistel4 (add U ⟨A * m00, A * m01, G * m00, G * m01⟩))) 36 := by
  intro l hl hall
  match l, hl, hall with
  | [], _, _ => simp
  | U₀ :: t, hl, hall =>
    obtain ⟨hf, hx⟩ := hall U₀ (by simp)
    obtain ⟨s0, s1, s2, s3⟩ := hf.sols
    obtain ⟨x1, x2⟩ := hf.xor hx
    have pat := pattern ⟨⟨A * m00, A * m01, G * m00, G * m01⟩, e₀, e₁, e₂, e₃⟩ m00 m01 A G hm hAG
      rfl (live_of_sol s0) (live_of_sol s1) (live_of_sol s2) (live_of_sol s3) x1 x2
    rcases pat with ⟨k0, k1⟩ | ⟨k1, k2⟩ | ⟨k2, k3⟩ | ⟨k0, k1, k2⟩ | ⟨k1, k2, k3⟩ | ⟨k0, k1, k2⟩
    · exact adj_bound (fun U => U) (fun _ _ h => h) k0.atMost k1.atMost
        (fun U hU => ⟨hU.1.sols.1, hU.1.sols.2.1⟩) _ hl hall
    · exact adj_bound feistelRound fr_inj k1.atMost k2.atMost
        (fun U hU => ⟨hU.1.sols.2.1, hU.1.sols.2.2.1⟩) _ hl hall
    · exact adj_bound (fun U => feistelRound (feistelRound U)) fr2_inj k2.atMost k3.atMost
        (fun U hU => ⟨hU.1.sols.2.2.1, hU.1.sols.2.2.2⟩) _ hl hall
    · exact gap_bound (fun U => U) (fun _ _ h => h) k1.2.1 k0.atMost k2.atMost
        (fun U hU => ⟨hU.1.sols.1, k1.line hU.1.sols.2.1, hU.1.sols.2.2.1⟩) _ hl hall
    · exact gap_bound feistelRound fr_inj k2.2.1 k1.atMost k3.atMost
        (fun U hU => ⟨hU.1.sols.2.1, k2.line hU.1.sols.2.2.1, hU.1.sols.2.2.2⟩) _ hl hall
    · have := hh_bound (P := fun U => Follows ⟨⟨A * m00, A * m01, G * m00, G * m01⟩, e₀, e₁, e₂, e₃⟩ U ∧
          xorFree (feistel4 U) (feistel4 (add U ⟨A * m00, A * m01, G * m00, G * m01⟩)))
        k1.2.1 k0.atMost
        (fun U hU => ⟨hU.1.sols.1, k1.line hU.1.sols.2.1, k2.line hU.1.sols.2.2.1⟩) _ hl hall
      omega

/-! ## Two rounds -/

theorem add_left_cancel' {U X Y : St p} (h : add U X = add U Y) : X = Y := by
  have ha := congrArg St.a h
  have hb := congrArg St.b h
  have hc := congrArg St.c h
  have hd := congrArg St.d h
  simp only [add] at ha hb hc hd
  apply St.ext' <;> grind

theorem sl2Step_inj (M : Mat p) (hM : M.det = 1) {s t : St p} (h : sl2Step M s = sl2Step M t) :
    s = t := by
  rw [← sl2_left_inv M hM s, ← sl2_left_inv M hM t, h]

/-- If round 1's cross-mix sees no `b`/`d` difference, round 2's Feistel step
sees `(A·v, G·v)` with `(A, G) ≠ 0` (the computation inside Theorem D). -/
theorem second_input_diff (K₁ K₂ : Key p) (hK₁ : K₁.Lin) (S S' : St p) (hne : S ≠ S')
    (h1 : xorFree (feistel4 (sl2Step K₁.M S)) (feistel4 (sl2Step K₁.M S'))) :
    ∃ A G : F, ¬(A = 0 ∧ G = 0) ∧
      sl2Step K₂.M (round K₁ S') = add (sl2Step K₂.M (round K₁ S))
        ⟨A * K₂.M.m00, A * K₂.M.m01, G * K₂.M.m00, G * K₂.M.m01⟩ := by
  have hT := dx_of_xorFree h1
  generalize hea : (feistel4 (sl2Step K₁.M S')).a - (feistel4 (sl2Step K₁.M S)).a = ea
    at hT
  generalize hec : (feistel4 (sl2Step K₁.M S')).c - (feistel4 (sl2Step K₁.M S)).c = ec
    at hT
  have hR : round K₁ S' = dx (round K₁ S) ((ea + ec * 196883) * K₁.ra)
      (ec + (ea + ec * 196883) * 143) := by
    unfold round; rw [hT, crossMix_dx, rotStep_dx]
  refine ⟨(ea + ec * 196883) * K₁.ra, ec + (ea + ec * 196883) * 143,
    ?_, ?_⟩
  · rintro ⟨hA, hC⟩
    have h2s := hK₁.ra_ne_zero
    have hA' : ea + ec * 196883 = 0 :=
      (Modulus.good (p := p)).cancel h2s (by grind)
    have hec0 : ec = 0 := by grind
    have hea0 : ea = 0 := by grind
    rw [hea0, hec0] at hT
    apply hne
    have hT0 : feistel4 (sl2Step K₁.M S') = feistel4 (sl2Step K₁.M S) := by
      rw [hT]; apply St.ext' <;> simp only [dx] <;> grind
    have hT1 := congrArg feistel4Inv hT0
    rw [feistel4_left_inv, feistel4_left_inv] at hT1
    exact (sl2Step_inj _ (hK₁.det) hT1).symm
  · rw [hR, sl2Step_dx]

/-- `S` is a right pair for a two-round trail that keeps the XORs out of play:
the pair `(S, S + Δ)` keeps the first round's cross-mix XOR-free, enters the
second round's Feistel step with difference `Δ₂`, shows the fold output
differences `e₀ … e₃` there, and keeps the second round's cross-mix XOR-free. -/
def TwoRoundRP (K₁ K₂ : Key p) (Δ Δ₂ : St p) (e₀ e₁ e₂ e₃ : F × F) (S : St p) : Prop :=
  xorFree (feistel4 (sl2Step K₁.M S)) (feistel4 (sl2Step K₁.M (add S Δ))) ∧
  sl2Step K₂.M (round K₁ (add S Δ)) = add (sl2Step K₂.M (round K₁ S)) Δ₂ ∧
  Follows ⟨Δ₂, e₀, e₁, e₂, e₃⟩ (sl2Step K₂.M (round K₁ S)) ∧
  xorFree (feistel4 (sl2Step K₂.M (round K₁ S)))
    (feistel4 (sl2Step K₂.M (round K₁ (add S Δ))))

/-- **Theorem E.**  For any valid key `K₁` and any key `K₂` with a sound linear
part, any nonzero input difference
`Δ`, any second-round input difference `Δ₂` and any second-round fold output
differences `e₀ … e₃`, at most 36 states are right pairs.  Every two-round trail
that keeps the XORs out of play fixes all of these data, so it has at most 36
right pairs among the p⁴ ≈ 2²⁴⁴ states. -/
theorem two_round_right_pairs (K₁ K₂ : Key p) (hK₁ : K₁.Valid) (hK₂ : K₂.Lin) (Δ Δ₂ : St p)
    (hΔ : Δ ≠ ⟨0, 0, 0, 0⟩) (e₀ e₁ e₂ e₃ : F × F) :
    AtMost (TwoRoundRP K₁ K₂ Δ Δ₂ e₀ e₁ e₂ e₃) 36 := by
  intro l hl hall
  match l, hl, hall with
  | [], _, _ => simp
  | S₀ :: t, hl, hall =>
    obtain ⟨h1, h2, _, _⟩ := hall S₀ (by simp)
    have hne : S₀ ≠ add S₀ Δ := by
      intro h
      apply hΔ
      have ha := congrArg St.a h
      have hb := congrArg St.b h
      have hc := congrArg St.c h
      have hd := congrArg St.d h
      simp only [add] at ha hb hc hd
      apply St.ext' <;> simp only <;> grind
    obtain ⟨A, G, hAG, hU⟩ := second_input_diff K₁ K₂ hK₁.toLin S₀ (add S₀ Δ) hne h1
    rw [h2] at hU
    have hΔ₂ := add_left_cancel' hU
    subst hΔ₂
    exact AtMost.of_inj (P := TwoRoundRP K₁ K₂ Δ _ e₀ e₁ e₂ e₃)
      (fun S => sl2Step K₂.M (round K₁ S))
      (feistel_bound _ _ A G (hK₂.m01) hAG e₀ e₁ e₂ e₃)
      (fun S hS => ⟨hS.2.2.1, by rw [← hS.2.1]; exact hS.2.2.2⟩)
      (fun S S' _ _ e => round_injective hK₁ (sl2Step_inj _ (hK₂.det) e))
      _ hl hall

end MonsterHash.RightPairs
