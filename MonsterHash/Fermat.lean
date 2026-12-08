/-
Fermat's little theorem in `Fin p`, and the consequence Theorem B needs:
for a prime `p ≡ 3 (mod 4)`, `-1` is not a square, so `x² + y² = 0 ⇒ x = y = 0`.

Proof of Fermat: multiplication by `a ≠ 0` permutes the nonzero residues
(injective by Euclid's lemma, surjective by the pigeonhole lemma
`List.Nodup.length_le_of_subset`), so the product of all nonzero residues
equals `a^(p-1)` times itself.
-/
import MonsterHash.Fold

namespace MonsterHash
open Fold

variable {p : Nat} [NeZero p]

/-- Product of a list of residues. -/
def lprod : List (Fin p) → Fin p
  | [] => 1
  | x :: xs => x * lprod xs

theorem lprod_perm {l₁ l₂ : List (Fin p)} (h : l₁.Perm l₂) : lprod l₁ = lprod l₂ := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp only [lprod, ih]
  | swap x y l => simp only [lprod]; grind
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem lprod_map_mul (a : Fin p) (l : List (Fin p)) :
    lprod (l.map (a * ·)) = a ^ l.length * lprod l := by
  induction l with
  | nil => simp only [List.map_nil, lprod, List.length_nil, pow_zero']; grind
  | cons x t ih =>
    simp only [List.map_cons, lprod, List.length_cons, ih, pow_succ']
    grind

theorem one_ne_zero_of_two_le (h : 2 ≤ p) : (1 : Fin p) ≠ 0 := by
  intro h1
  have := congrArg Fin.val h1
  have e : (1 : Fin p).val = 1 := by show 1 % p = 1; exact Nat.mod_eq_of_lt (by omega)
  rw [e] at this
  simp at this

theorem lprod_ne_zero (hpr : IsPrime p) :
    ∀ l : List (Fin p), (∀ x ∈ l, x ≠ 0) → lprod l ≠ 0
  | [], _ => one_ne_zero_of_two_le hpr.1
  | x :: t, h => by
    intro h0
    rcases mul_eq_zero_of_prime hpr h0 with h1 | h1
    · exact h x (List.mem_cons_self ..) h1
    · exact lprod_ne_zero hpr t (fun y hy => h y (List.mem_cons_of_mem _ hy)) h1

/-- The nonzero residues, as a duplicate-free list. -/
def nonzeros (p : Nat) [NeZero p] : List (Fin p) :=
  (List.finRange p).filter (fun x => decide (x ≠ 0))

theorem nonzeros_nodup : (nonzeros p).Nodup :=
  (List.nodup_finRange p).sublist List.filter_sublist

theorem mem_nonzeros {x : Fin p} : x ∈ nonzeros p ↔ x ≠ 0 := by
  simp [nonzeros]

theorem nonzeros_length : (nonzeros p).length = p - 1 := by
  have hs := length_split (List.finRange p) (fun x => decide (x ≠ 0))
  rw [List.length_finRange] at hs
  have hz : ((List.finRange p).filter (fun x => !decide (x ≠ 0))).length = 1 := by
    have nd : ((List.finRange p).filter (fun x => !decide (x ≠ 0))).Nodup :=
      (List.nodup_finRange p).sublist List.filter_sublist
    have le1 := length_le_one nd (by intro x hx y hy; simp at hx hy; rw [hx, hy])
    have mem0 : (0 : Fin p) ∈ (List.finRange p).filter (fun x => !decide (x ≠ 0)) := by simp
    have := List.length_pos_of_mem mem0
    omega
  unfold nonzeros
  omega

/-- **Fermat's little theorem** in `Fin p`. -/
theorem fermat (hpr : IsPrime p) {a : Fin p} (ha : a ≠ 0) : a ^ (p - 1) = 1 := by
  let L := nonzeros p
  let M := L.map (a * ·)
  have hMnd : M.Nodup := by
    rw [List.nodup_iff_pairwise_ne]
    apply List.Pairwise.map _ _ ((List.nodup_iff_pairwise_ne).1 nonzeros_nodup)
    intro x y hxy hax
    apply hxy
    have h1 : a * (x - y) = 0 := by grind
    rcases mul_eq_zero_of_prime hpr h1 with h | h
    · exact absurd h ha
    · grind
  have hML : ∀ y, y ∈ M → y ∈ L := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    rw [mem_nonzeros] at hx ⊢
    intro h0
    rcases mul_eq_zero_of_prime hpr h0 with h | h
    · exact ha h
    · exact hx h
  have hLM : ∀ y, y ∈ L → y ∈ M := by
    intro y hy
    apply Classical.byContradiction
    intro hny
    have nd : (y :: M).Nodup := List.nodup_cons.2 ⟨hny, hMnd⟩
    have := nd.length_le_of_subset (l₂ := L) (by
      intro z hz
      rcases List.mem_cons.1 hz with rfl | hz
      · exact hy
      · exact hML z hz)
    simp [M] at this
    omega
  have hperm : M.Perm L :=
    (List.perm_ext_iff_of_nodup hMnd nonzeros_nodup).2 (fun y => ⟨hML y, hLM y⟩)
  have h1 := lprod_perm hperm
  rw [lprod_map_mul] at h1
  have hP := lprod_ne_zero hpr L (fun x hx => mem_nonzeros.1 hx)
  have h2 : (a ^ L.length - 1) * lprod L = 0 := by grind
  rcases mul_eq_zero_of_prime hpr h2 with h | h
  · have hl : L.length = p - 1 := nonzeros_length
    rw [← hl]; grind
  · exact absurd h hP

/-- For a prime `p ≡ 3 (mod 4)`, `-1` is not a square. -/
theorem neg_one_not_square (hpr : IsPrime p) (h4 : p % 4 = 3) (x : Fin p) : x * x ≠ -1 := by
  intro hx
  have h3 : 3 ≤ p := by omega
  have hx0 : x ≠ 0 := by
    intro h; rw [h] at hx
    exact one_ne_neg_one_of_three_le h3 (by grind)
  have hf := fermat hpr hx0
  have e : p - 1 = 2 * (2 * ((p - 3) / 4) + 1) := by omega
  rw [e, pow_mul'] at hf
  have hx2 : x ^ 2 = -1 := by grind
  rw [hx2, neg_one_pow_odd] at hf
  exact one_ne_neg_one_of_three_le h3 hf.symm

theorem sumsq_eq_zero (hpr : IsPrime p) (h4 : p % 4 = 3) (x y : Fin p)
    (h : x * x + y * y = 0) : x = 0 ∧ y = 0 := by
  by_cases hy : y = 0
  · subst hy
    have : x * x = 0 := by grind
    rcases mul_eq_zero_of_prime hpr this with h | h <;> exact ⟨h, rfl⟩
  · exfalso
    have hyw : y * y ^ (p - 2) = 1 := by
      have hf := fermat hpr hy
      have e : p - 1 = (p - 2) + 1 := by have := hpr.1; omega
      rw [e, pow_succ'] at hf
      grind
    apply neg_one_not_square hpr h4 (x * y ^ (p - 2))
    grind

/-- Every prime `p ≡ 3 (mod 4)` satisfies Theorem B's hypotheses. -/
theorem good_of_prime (hpr : IsPrime p) (h4 : p % 4 = 3) : Good p where
  three_le := by omega
  odd := by omega
  dom := fun _ _ h => mul_eq_zero_of_prime hpr h
  sumsq := sumsq_eq_zero hpr h4

/-- Every prime `p ≡ 3 (mod 4)` with `p ≥ 7` satisfies the hypotheses of Theorems C–G. -/
theorem modulus_of_prime (hpr : IsPrime p) (h4 : p % 4 = 3) (h7 : 7 ≤ p) : Modulus p :=
  ⟨good_of_prime hpr h4, h7⟩

/-- **Theorem B for every prime `p ≡ 3 (mod 4)`, `p ≥ 7`.** -/
theorem fold_max_differential_of_prime (hpr : IsPrime p) (h4 : p % 4 = 3) (h7 : 7 ≤ p)
    {a b a' b' : Fin p} (hab : ¬(a = 0 ∧ b = 0)) (L : List (Fin p × Fin p)) (hL : L.Nodup)
    (hsol : ∀ z ∈ L, Sol a b a' b' z) :
    L.length ≤ p ∧ (L.length = p → Mirror a b a' b') ∧ (¬Mirror a b a' b' → L.length ≤ 6) :=
  max_differential (good_of_prime hpr h4) h7 hab L hL hsol

end MonsterHash
