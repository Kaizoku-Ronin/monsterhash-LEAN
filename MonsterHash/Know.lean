/-
Counting right pairs by what they pin down.

`zs U k` (`k = 0 … 5`) are the fold inputs along one Feistel step: `zs U 0 = (a, b)`,
`zs U 1 = (c, d)`, `zs U (k+2) = zs U k + F (zs U (k+1))`.  Fold `j` (counting from 0)
reads `zs U (j+1)`; the Feistel output is `(zs U 4, zs U 5)`, so the cross-mix's own
fold reads `(Y U 4, Y U 5)`.  Coordinate `n` is `X U (n/2)` for even `n`, `Y U (n/2)` for odd.

`Img P S b`: on the states satisfying `P`, the coordinates listed in `S` take at most `b`
joint values.  A *step* adds one coordinate whose value, once the listed ones are fixed,
has at most `c` possibilities (`Fib P S n c`); then `Img P (n :: S) (b * c)`.  When `S`
contains two consecutive fold inputs, the state is fixed and `P` has at most `b` elements.
-/
import MonsterHash.Poly

namespace MonsterHash.Know
open MonsterHash MonsterHash.Fold MonsterHash.Round MonsterHash.Shortcut MonsterHash.TwoRounds
  MonsterHash.RightPairs MonsterHash.CrossMix MonsterHash.Poly

set_option linter.unusedSectionVars false

variable {p : Nat} [NeZero p] [Modulus p]
local notation "F" => Fin p

/-! ## Fold inputs along the Feistel step -/

def zs (U : St p) : Nat → F × F
  | 0 => (U.a, U.b)
  | 1 => fin U
  | 2 => fin (feistelRound U)
  | 3 => fin (feistelRound (feistelRound U))
  | 4 => fin (feistelRound (feistelRound (feistelRound U)))
  | _ => fin (feistel4 U)

def X (U : St p) (k : Nat) : F := (zs U k).1
def Y (U : St p) (k : Nat) : F := (zs U k).2

theorem X_rel (U : St p) : ∀ k, k ≤ 3 →
    X U (k + 2) = X U k + (bsFold (X U (k + 1)) (Y U (k + 1))).1
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl

theorem Y_rel (U : St p) : ∀ k, k ≤ 3 →
    Y U (k + 2) = Y U k + (bsFold (X U (k + 1)) (Y U (k + 1))).2
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl

theorem zs_fin (U : St p) : zs U 1 = fin U := rfl

/-- Two consecutive fold inputs fix the state. -/
theorem pair_inj {U U' : St p} : ∀ k, k ≤ 4 → zs U k = zs U' k → zs U (k + 1) = zs U' (k + 1) →
    U = U'
  | 0, _, h0, h1 => by
    simp only [zs, fin, Prod.mk.injEq] at h0 h1
    apply St.ext' <;> grind
  | 1, _, h0, h1 => fr_pair_inj h0 h1
  | 2, _, h0, h1 => feistelRound_inj (fr_pair_inj h0 h1)
  | 3, _, h0, h1 => feistelRound_inj (feistelRound_inj (fr_pair_inj h0 h1))
  | 4, _, h0, h1 => feistelRound_inj (feistelRound_inj (feistelRound_inj (fr_pair_inj h0 h1)))

/-! ## Coordinates and knowledge -/

def W (U : St p) (n : Nat) : F := if n % 2 = 0 then X U (n / 2) else Y U (n / 2)

theorem W_even (U : St p) (k : Nat) : W U (2 * k) = X U k := by
  unfold W
  rw [ite_eq_left (by omega)]
  congr 1; omega

theorem W_odd (U : St p) (k : Nat) : W U (2 * k + 1) = Y U k := by
  unfold W
  rw [ite_eq_right (by omega)]
  congr 1; omega

/-- On `P`, the coordinates `S` take at most `b` joint values. -/
def Img (P : St p → Prop) (S : List Nat) (b : Nat) : Prop :=
  AtMost (fun l : List F => ∃ U, P U ∧ S.map (W U) = l) b

/-- Once the coordinates `S` are fixed, coordinate `n` has at most `c` values. -/
def Fib (P : St p → Prop) (S : List Nat) (n c : Nat) : Prop :=
  ∀ l, AtMost (fun t => ∃ U, P U ∧ S.map (W U) = l ∧ W U n = t) c

theorem det {S : List Nat} {n : Nat} (hn : n ∈ S) {U U' : St p}
    (h : S.map (W U) = S.map (W U')) : W U n = W U' n := by
  induction S with
  | nil => simp at hn
  | cons m S ih =>
    simp only [List.map_cons, List.cons.injEq] at h
    rcases List.mem_cons.1 hn with rfl | hn
    · exact h.1
    · exact ih hn h.2

theorem img_nil (P : St p → Prop) : Img P [] 1 := by
  intro l hl hall
  apply length_le_one hl
  intro x hx y hy
  obtain ⟨_, _, hx'⟩ := hall x hx
  obtain ⟨_, _, hy'⟩ := hall y hy
  rw [← hx', ← hy']; rfl

theorem img_cons {P : St p → Prop} {S : List Nat} {n a c : Nat} (hI : Img P S a)
    (hF : Fib P S n c) : Img P (n :: S) (a * c) := by
  apply AtMost.fiber (fun l : List F => l.tail) hI
  · intro l ⟨U, hU, hl⟩
    exact ⟨U, hU, by rw [← hl]; rfl⟩
  · intro l₀
    apply AtMost.of_inj (fun l : List F => l.headD 0) (hF l₀)
    · intro l ⟨⟨U, hU, hl⟩, ht⟩
      refine ⟨U, hU, ?_, ?_⟩
      · rw [← ht, ← hl]; rfl
      · rw [← hl]; rfl
    · intro l l' ⟨⟨U, _, hl⟩, ht⟩ ⟨⟨U', _, hl'⟩, ht'⟩ e
      rw [← hl, ← hl'] at e ⊢
      simp only [List.map_cons, List.headD_cons] at e ⊢
      rw [← hl] at ht
      rw [← hl'] at ht'
      simp only [List.map_cons, List.tail_cons] at ht ht'
      rw [e, ht, ht']

/-- Add two coordinates at once (a pinned fold input). -/
theorem img_cons2 {P : St p → Prop} {S : List Nat} {n₁ n₂ a c : Nat} (hI : Img P S a)
    {Q : F × F → Prop} (hQ : AtMost Q c) (hP : ∀ U, P U → Q (W U n₁, W U n₂)) :
    Img P (n₁ :: n₂ :: S) (a * c) := by
  apply AtMost.fiber (fun l : List F => l.tail.tail) hI
  · intro l ⟨U, hU, hl⟩
    exact ⟨U, hU, by rw [← hl]; rfl⟩
  · intro l₀
    apply AtMost.of_inj (fun l : List F => (l.headD 0, l.tail.headD 0)) hQ
    · intro l ⟨⟨U, hU, hl⟩, _⟩
      rw [← hl]
      exact hP U hU
    · intro l l' ⟨⟨U, _, hl⟩, ht⟩ ⟨⟨U', _, hl'⟩, ht'⟩ e
      rw [← hl] at ht e ⊢
      rw [← hl'] at ht' e ⊢
      simp only [List.map_cons, List.tail_cons, List.headD_cons, Prod.mk.injEq] at ht ht' e ⊢
      rw [e.1, e.2, ht, ht']

/-- Two consecutive fold inputs known: the state is fixed. -/
theorem img_final {P : St p → Prop} {S : List Nat} {b : Nat} (hI : Img P S b) (k : Nat)
    (hk : k ≤ 4) (h1 : 2 * k ∈ S) (h2 : 2 * k + 1 ∈ S) (h3 : 2 * (k + 1) ∈ S)
    (h4 : 2 * (k + 1) + 1 ∈ S) : AtMost P b := by
  apply AtMost.of_inj (fun U => S.map (W U)) hI (fun U hU => ⟨U, hU, rfl⟩)
  intro U U' _ _ e
  have e1 := det h1 e
  have e2 := det h2 e
  have e3 := det h3 e
  have e4 := det h4 e
  rw [W_even, W_even] at e1 e3
  rw [W_odd, W_odd] at e2 e4
  exact pair_inj k hk (Prod.ext e1 e2) (Prod.ext e3 e4)

/-! ## Fibre counting helpers -/

/-- A coordinate fixed by the others (or constant on `P`): one value. -/
theorem fib_one {P : St p → Prop} {S : List Nat} {n : Nat}
    (h : ∀ U U', P U → P U' → S.map (W U) = S.map (W U') → W U n = W U' n) : Fib P S n 1 := by
  intro l L hL hall
  apply length_le_one hL
  intro x hx y hy
  obtain ⟨U, hU, hl, rfl⟩ := hall x hx
  obtain ⟨U', hU', hl', rfl⟩ := hall y hy
  exact h U U' hU hU' (hl.trans hl'.symm)

/-- A coordinate fixed by the others and a bit with at most `c` values. -/
theorem fib_bit {P : St p → Prop} {S : List Nat} {n c : Nat} {β : Type} [DecidableEq β]
    (g : F → β) {Q : β → Prop} (hQ : AtMost Q c) (hg : ∀ U, P U → Q (g (W U n)))
    (h : ∀ U U', P U → P U' → S.map (W U) = S.map (W U') → g (W U n) = g (W U' n) →
      W U n = W U' n) : Fib P S n c := by
  intro l
  apply AtMost.of_inj g hQ
  · intro t ⟨U, hU, _, ht⟩; rw [← ht]; exact hg U hU
  · intro t t' ⟨U, hU, hl, ht⟩ ⟨U', hU', hl', ht'⟩ e
    rw [← ht, ← ht'] at e ⊢
    exact h U U' hU hU' (hl.trans hl'.symm) e

/-- Union over at most `c` classes, each with at most `d` values. -/
theorem AtMost.bUnion {α β : Type} {Q : β → Prop} {R : β → α → Prop} {c d : Nat}
    (hQ : AtMost Q c) (hR : ∀ s, Q s → AtMost (R s) d) :
    AtMost (fun t => ∃ s, Q s ∧ R s t) (c * d) := by
  classical
  intro L hL hall
  match L, hL, hall with
  | [], _, _ => simp
  | t₀ :: rest, hL, hall =>
    obtain ⟨s₀, _, _⟩ := hall t₀ (by simp)
    let g : α → β := fun t => if h : ∃ s, Q s ∧ R s t then Classical.choose h else s₀
    have hg : ∀ t, (∃ s, Q s ∧ R s t) → Q (g t) ∧ R (g t) t := by
      intro t h
      simp only [g, dite_eq_left h]
      exact Classical.choose_spec h
    apply AtMost.fiber g hQ (fun t ht => (hg t ht).1) _ _ hL hall
    intro y
    by_cases hy : Q y
    · exact (hR y hy).mono (fun t ⟨ht, e⟩ => e ▸ (hg t ht).2)
    · intro L' _ hall'
      match L' with
      | [] => simp
      | t :: _ =>
        obtain ⟨ht, e⟩ := hall' t (by simp)
        exact absurd (e ▸ (hg t ht).1) hy

/-- Two values at most: `±1`. -/
theorem pm_atMost : AtMost (fun s : F => s = 1 ∨ s = -1) 2 := sgn_atMost

end MonsterHash.Know
