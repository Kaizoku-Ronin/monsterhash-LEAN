/-
Polynomial algebra over 𝔽ₚ, for degree arguments.

A polynomial is a list of coefficients, constant term first, evaluated by `Poly.peval`.  This
file adds sums, scalings and products with their evaluation rules, and exact degrees:
`Exact q n` says that the coefficients of `q` beyond `n` vanish and the one of degree `n` does not.

* Over a field exact degrees add under products (`Exact.mul`), and a sum or difference keeps the
  larger exact degree (`Exact.add_low`, `Exact.sub_low`, `Exact.low_sub`).
* A polynomial of exact degree `n` that vanishes at every point of 𝔽ₚ forces `p ≤ n`
  (`Exact.p_le`): it has at most `n` roots.
* `both f = f 1 · f (-1)` is a product over the two values of a sign.  If each factor has exact
  degree at most `N`, the product has exact degree at most `2N` (`Exact.both`), and it vanishes
  wherever one factor does (`peval_both_zero`).  Nesting `both` handles several signs at once.
* `lin4` is a functional applied to four coordinate polynomials, minus a constant.  If the four
  have distinct exact degrees, at least 1, it has exact degree at least 1 whenever the
  functional is nonzero (`lin4_exact`).
-/
import MonsterHash.Poly

namespace MonsterHash.PolyAlg
open MonsterHash MonsterHash.Fold MonsterHash.Poly

set_option linter.unusedSectionVars false

variable {p : Nat} [NeZero p] [Modulus p]
local notation "F" => Fin p

/-! ## Operations -/

def padd : List F → List F → List F
  | [], r => r
  | a :: q, [] => a :: q
  | a :: q, b :: r => (a + b) :: padd q r

def pscale (c : F) : List F → List F
  | [] => []
  | a :: q => (c * a) :: pscale c q

def psub (q r : List F) : List F := padd q (pscale (-1) r)

def pmul : List F → List F → List F
  | [], _ => []
  | a :: q, r => padd (pscale a r) (0 :: pmul q r)

/-- The constant `c`. -/
def pC (c : F) : List F := [c]

/-! ## Evaluation -/

theorem peval_nil (t : F) : peval [] t = 0 := rfl

theorem peval_cons (a : F) (q : List F) (t : F) : peval (a :: q) t = a + t * peval q t := rfl

theorem peval_padd : ∀ (q r : List F) (t : F), peval (padd q r) t = peval q t + peval r t
  | [], r, t => by simp only [padd, peval_nil]; grind
  | a :: q, [], t => by simp only [padd, peval_nil]; grind
  | a :: q, b :: r, t => by
    simp only [padd, peval_cons]
    rw [peval_padd q r t]
    grind

theorem peval_pscale (c : F) : ∀ (q : List F) (t : F), peval (pscale c q) t = c * peval q t
  | [], t => by simp only [pscale, peval_nil]; grind
  | a :: q, t => by
    simp only [pscale, peval_cons]
    rw [peval_pscale c q t]
    grind

theorem peval_psub (q r : List F) (t : F) : peval (psub q r) t = peval q t - peval r t := by
  simp only [psub, peval_padd, peval_pscale]; grind

theorem peval_pmul : ∀ (q r : List F) (t : F), peval (pmul q r) t = peval q t * peval r t
  | [], r, t => by simp only [pmul, peval_nil]; grind
  | a :: q, r, t => by
    simp only [pmul, peval_padd, peval_pscale, peval_cons]
    rw [peval_pmul q r t]
    grind

theorem peval_pC (c t : F) : peval (pC c) t = c := by simp only [pC, peval_cons, peval_nil]; grind

/-! ## Coefficients -/

def coeff (q : List F) (k : Nat) : F := q.getD k 0

theorem coeff_nil (k : Nat) : coeff ([] : List F) k = 0 := by simp [coeff]

theorem coeff_cons_zero (a : F) (q : List F) : coeff (a :: q) 0 = a := by simp [coeff]

theorem coeff_cons_succ (a : F) (q : List F) (k : Nat) : coeff (a :: q) (k + 1) = coeff q k := by
  simp [coeff]

theorem coeff_padd : ∀ (q r : List F) (k : Nat), coeff (padd q r) k = coeff q k + coeff r k
  | [], r, k => by simp only [padd, coeff_nil]; grind
  | a :: q, [], k => by simp only [padd, coeff_nil]; grind
  | a :: q, b :: r, 0 => by simp only [padd, coeff_cons_zero]
  | a :: q, b :: r, k + 1 => by simp only [padd, coeff_cons_succ]; exact coeff_padd q r k

theorem coeff_pscale (c : F) : ∀ (q : List F) (k : Nat), coeff (pscale c q) k = c * coeff q k
  | [], k => by simp only [pscale, coeff_nil]; grind
  | a :: q, 0 => by simp only [pscale, coeff_cons_zero]
  | a :: q, k + 1 => by simp only [pscale, coeff_cons_succ]; exact coeff_pscale c q k

theorem coeff_psub (q r : List F) (k : Nat) : coeff (psub q r) k = coeff q k - coeff r k := by
  simp only [psub, coeff_padd, coeff_pscale]; grind

theorem coeff_pC_zero (c : F) : coeff (pC c) 0 = c := by simp [pC, coeff]

theorem coeff_pC_succ (c : F) (k : Nat) : coeff (pC c) (k + 1) = 0 := by simp [pC, coeff]

/-! ## Degrees -/

/-- Every coefficient of degree above `n` vanishes. -/
def DegLe (q : List F) (n : Nat) : Prop := ∀ k, n < k → coeff q k = 0

/-- Degree exactly `n`. -/
structure Exact (q : List F) (n : Nat) : Prop where
  deg : DegLe q n
  top : coeff q n ≠ 0

theorem DegLe.mono {q : List F} {n m : Nat} (h : DegLe q n) (hnm : n ≤ m) : DegLe q m :=
  fun k hk => h k (by omega)

theorem DegLe.add {q r : List F} {n : Nat} (hq : DegLe q n) (hr : DegLe r n) :
    DegLe (padd q r) n := fun k hk => by rw [coeff_padd, hq k hk, hr k hk]; grind

theorem DegLe.scale {q : List F} {n : Nat} (c : F) (hq : DegLe q n) : DegLe (pscale c q) n :=
  fun k hk => by rw [coeff_pscale, hq k hk]; grind

theorem DegLe.sub {q r : List F} {n : Nat} (hq : DegLe q n) (hr : DegLe r n) :
    DegLe (psub q r) n := fun k hk => by rw [coeff_psub, hq k hk, hr k hk]; grind

theorem degLe_pC (c : F) : DegLe (pC c) 0 := fun k hk => by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  exact coeff_pC_succ c j

theorem exact_pC {c : F} (hc : c ≠ 0) : Exact (pC c) 0 := ⟨degLe_pC c, by rw [coeff_pC_zero]; exact hc⟩

theorem degLe_lin (a d : F) : DegLe [a, d] 1 := fun k hk => by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
  simp [coeff]

theorem exact_lin (a : F) {d : F} (hd : d ≠ 0) : Exact [a, d] 1 :=
  ⟨degLe_lin a d, by simpa [coeff] using hd⟩

theorem peval_lin (a d t : F) : peval [a, d] t = a + t * d := by
  simp only [peval_cons, peval_nil]; grind

/-- Multiplying by a polynomial whose coefficients all vanish gives one whose coefficients all
vanish. -/
theorem coeff_pmul_zero : ∀ (q r : List F), (∀ j, coeff q j = 0) → ∀ k, coeff (pmul q r) k = 0
  | [], r, _, k => by simp only [pmul, coeff_nil]
  | a :: q, r, h, k => by
    have ha : a = 0 := by have := h 0; rwa [coeff_cons_zero] at this
    have hq : ∀ j, coeff q j = 0 := fun j => by have := h (j + 1); rwa [coeff_cons_succ] at this
    simp only [pmul, coeff_padd, coeff_pscale, ha]
    cases k with
    | zero => rw [coeff_cons_zero]; grind
    | succ k => rw [coeff_cons_succ, coeff_pmul_zero q r hq k]; grind

/-- …and so does multiplying by one on the right. -/
theorem coeff_pmul_zero_right : ∀ (q r : List F), (∀ j, coeff r j = 0) →
    ∀ k, coeff (pmul q r) k = 0
  | [], r, _, k => by simp only [pmul, coeff_nil]
  | a :: q, r, h, k => by
    simp only [pmul, coeff_padd, coeff_pscale, h]
    cases k with
    | zero => rw [coeff_cons_zero]; grind
    | succ k => rw [coeff_cons_succ, coeff_pmul_zero_right q r h k]; grind

/-- The top coefficient of a product. -/
theorem pmul_top : ∀ (q r : List F) (n m : Nat), DegLe q n → DegLe r m →
    DegLe (pmul q r) (n + m) ∧ coeff (pmul q r) (n + m) = coeff q n * coeff r m
  | [], r, n, m, _, _ => by
    refine ⟨fun k _ => ?_, ?_⟩ <;> simp only [pmul, coeff_nil] <;> grind
  | a :: q, r, n, m, hq, hr => by
    have hcoef : ∀ k, coeff (pmul (a :: q) r) k = a * coeff r k + coeff (0 :: pmul q r) k := by
      intro k; simp only [pmul, coeff_padd, coeff_pscale]
    cases n with
    | zero =>
      have hq0 : ∀ j, coeff q j = 0 := fun j => by
        have := hq (j + 1) (by omega); rwa [coeff_cons_succ] at this
      have hz := coeff_pmul_zero q r hq0
      have hc : ∀ k, coeff (0 :: pmul q r) k = 0 := fun k => by
        cases k with
        | zero => rw [coeff_cons_zero]
        | succ k => rw [coeff_cons_succ, hz]
      refine ⟨fun k hk => ?_, ?_⟩
      · rw [hcoef, hc, hr k (by omega)]; grind
      · rw [hcoef, hc, coeff_cons_zero, Nat.zero_add]; grind
    | succ n =>
      have hq' : DegLe q n := fun j hj => by
        have := hq (j + 1) (by omega); rwa [coeff_cons_succ] at this
      obtain ⟨ih1, ih2⟩ := pmul_top q r n m hq' hr
      refine ⟨fun k hk => ?_, ?_⟩
      · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
        rw [hcoef, coeff_cons_succ, ih1 j (by omega), hr (j + 1) (by omega)]; grind
      · have e : n + 1 + m = (n + m) + 1 := by omega
        rw [hcoef, e, coeff_cons_succ, ih2, hr (n + m + 1) (by omega), coeff_cons_succ]; grind

theorem DegLe.mul {q r : List F} {n m : Nat} (hq : DegLe q n) (hr : DegLe r m) :
    DegLe (pmul q r) (n + m) := (pmul_top q r n m hq hr).1

theorem Exact.mul {q r : List F} {n m : Nat} (hq : Exact q n) (hr : Exact r m) :
    Exact (pmul q r) (n + m) := by
  obtain ⟨h1, h2⟩ := pmul_top q r n m hq.deg hr.deg
  exact ⟨h1, by rw [h2]; exact Modulus.mul_ne hq.top hr.top⟩

theorem Exact.scale {q : List F} {n : Nat} {c : F} (hc : c ≠ 0) (hq : Exact q n) :
    Exact (pscale c q) n :=
  ⟨hq.deg.scale c, by rw [coeff_pscale]; exact Modulus.mul_ne hc hq.top⟩

theorem Exact.add_low {q r : List F} {n m : Nat} (hq : Exact q n) (hr : DegLe r m) (h : m < n) :
    Exact (padd q r) n :=
  ⟨hq.deg.add (hr.mono (by omega)), by rw [coeff_padd, hr n h]; have := hq.top; grind⟩

theorem Exact.low_add {q r : List F} {n m : Nat} (hq : DegLe q m) (hr : Exact r n) (h : m < n) :
    Exact (padd q r) n :=
  ⟨(hq.mono (by omega)).add hr.deg, by rw [coeff_padd, hq n h]; have := hr.top; grind⟩

theorem Exact.sub_low {q r : List F} {n m : Nat} (hq : Exact q n) (hr : DegLe r m) (h : m < n) :
    Exact (psub q r) n := hq.add_low (hr.scale (-1)) h

theorem Exact.low_sub {q r : List F} {n m : Nat} (hq : DegLe q m) (hr : Exact r n) (h : m < n) :
    Exact (psub q r) n := Exact.low_add hq (hr.scale Modulus.neg_one_ne_zero) h

/-! ## Constant polynomials -/

/-- `q` is the constant `c`. -/
structure IsC (q : List F) (c : F) : Prop where
  deg : DegLe q 0
  val : coeff q 0 = c

theorem isC_pC (c : F) : IsC (pC c) c := ⟨degLe_pC c, coeff_pC_zero c⟩

theorem IsC.exact {q : List F} {c : F} (h : IsC q c) (hc : c ≠ 0) : Exact q 0 :=
  ⟨h.deg, by rw [h.val]; exact hc⟩

theorem IsC.allzero {q : List F} (h : IsC q 0) : ∀ k, coeff q k = 0 := fun k => by
  cases k with
  | zero => exact h.val
  | succ k => exact h.deg (k + 1) (by omega)

theorem IsC.sub {q r : List F} {c d : F} (hq : IsC q c) (hr : IsC r d) : IsC (psub q r) (c - d) :=
  ⟨hq.deg.sub hr.deg, by rw [coeff_psub, hq.val, hr.val]⟩

theorem IsC.mul {q r : List F} {c d : F} (hq : IsC q c) (hr : IsC r d) : IsC (pmul q r) (c * d) := by
  obtain ⟨h1, h2⟩ := pmul_top q r 0 0 hq.deg hr.deg
  exact ⟨h1, by rw [h2, hq.val, hr.val]⟩

theorem IsC.scale {q : List F} {c : F} (a : F) (hq : IsC q c) : IsC (pscale a q) (a * c) :=
  ⟨hq.deg.scale a, by rw [coeff_pscale, hq.val]⟩

theorem IsC.of_coeff {q r s : List F} {c d : F} (hr : IsC r c) (hs : IsC s d)
    (h : ∀ k, coeff q k = coeff r k - coeff s k) : IsC q (c - d) := by
  refine ⟨fun k hk => ?_, ?_⟩
  · rw [h, hr.deg k hk, hs.deg k hk]; grind
  · rw [h, hr.val, hs.val]

/-! ## Shifting by a constant -/

theorem coeff_sub_const_succ (q : List F) (c : F) (k : Nat) :
    coeff (psub q (pC c)) (k + 1) = coeff q (k + 1) := by
  rw [coeff_psub, coeff_pC_succ]; grind

theorem DegLe.sub_const {q : List F} {n : Nat} (c : F) (h : DegLe q n) : DegLe (psub q (pC c)) n :=
  h.sub ((degLe_pC c).mono (Nat.zero_le n))

theorem DegLe.of_sub_const {q : List F} {n : Nat} {c : F} (h : DegLe (psub q (pC c)) n) :
    DegLe q n := fun k hk => by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [← coeff_sub_const_succ q c j]; exact h _ hk

theorem Exact.sub_const {q : List F} {n : Nat} (c : F) (hn : 1 ≤ n) (h : Exact q n) :
    Exact (psub q (pC c)) n := by
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
  exact ⟨DegLe.sub_const c h.deg, by rw [coeff_sub_const_succ]; exact h.top⟩

theorem Exact.of_sub_const {q : List F} {n : Nat} {c : F} (hn : 1 ≤ n)
    (h : Exact (psub q (pC c)) n) : Exact q n := by
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
  exact ⟨DegLe.of_sub_const h.deg, by rw [← coeff_sub_const_succ q c]; exact h.top⟩

/-! ## The root bound -/

theorem peval_allzero : ∀ (q : List F), (∀ k, coeff q k = 0) → ∀ t, peval q t = 0
  | [], _, t => peval_nil t
  | a :: q, h, t => by
    have ha : a = 0 := by have := h 0; rwa [coeff_cons_zero] at this
    have hq : ∀ k, coeff q k = 0 := fun k => by have := h (k + 1); rwa [coeff_cons_succ] at this
    rw [peval_cons, ha, peval_allzero q hq t]; grind

theorem peval_take : ∀ (q : List F) (j : Nat), (∀ k, j ≤ k → coeff q k = 0) →
    ∀ t, peval (q.take j) t = peval q t
  | [], j, _, t => by simp
  | a :: q, 0, h, t => by
    rw [List.take_zero, peval_nil, peval_allzero (a :: q) (fun k => h k (Nat.zero_le k))]
  | a :: q, j + 1, h, t => by
    rw [List.take_succ_cons, peval_cons, peval_cons,
      peval_take q j (fun k hk => by have := h (k + 1) (by omega); rwa [coeff_cons_succ] at this)]

theorem coeff_mem_take : ∀ (q : List F) (n : Nat), coeff q n ≠ 0 → coeff q n ∈ q.take (n + 1)
  | [], n, h => absurd (coeff_nil n) h
  | a :: q, 0, _ => by simp [coeff_cons_zero]
  | a :: q, n + 1, h => by
    rw [coeff_cons_succ] at h ⊢
    rw [List.take_succ_cons]
    exact List.mem_cons_of_mem a (coeff_mem_take q n h)

/-- **Root bound.** A polynomial of exact degree `n` that vanishes on all of 𝔽ₚ forces `p ≤ n`. -/
theorem Exact.p_le {q : List F} {n : Nat} (hq : Exact q n) (hz : ∀ t, peval q t = 0) : p ≤ n := by
  have hroots := roots_le (q := q.take (n + 1)) ⟨coeff q n, coeff_mem_take q n hq.top, hq.top⟩
  have hl := hroots (List.finRange p) (List.nodup_finRange p) (fun t _ => by
    show peval (q.take (n + 1)) t = 0
    rw [peval_take q (n + 1) (fun k hk => hq.deg k (by omega))]; exact hz t)
  have hlen : (q.take (n + 1)).length ≤ n + 1 := by simp only [List.length_take]; omega
  simp only [List.length_finRange] at hl
  omega

/-! ## Products over a sign -/

/-- The product over the two values of a sign. -/
def both (f : F → List F) : List F := pmul (f 1) (f (-1))

theorem peval_both_zero {f : F → List F} {σ t : F} (hσ : σ = 1 ∨ σ = -1) (h : peval (f σ) t = 0) :
    peval (both f) t = 0 := by
  simp only [both, peval_pmul]
  rcases hσ with rfl | rfl <;> rw [h] <;> grind

theorem Exact.both {f : F → List F} {N : Nat}
    (h : ∀ σ : F, (σ = 1 ∨ σ = -1) → ∃ d, d ≤ N ∧ Exact (f σ) d) :
    ∃ d, d ≤ 2 * N ∧ Exact (both f) d := by
  obtain ⟨d1, h1, e1⟩ := h 1 (Or.inl rfl)
  obtain ⟨d2, h2, e2⟩ := h (-1) (Or.inr rfl)
  exact ⟨d1 + d2, by omega, Exact.mul e1 e2⟩

/-! ## A functional of four coordinate polynomials -/

/-- `η₁ P₁ + η₂ P₂ + η₃ P₃ + η₄ P₄ − e`. -/
def lin4 (η₁ η₂ η₃ η₄ e : F) (P₁ P₂ P₃ P₄ : List F) : List F :=
  padd (padd (padd (pscale η₁ P₁) (pscale η₂ P₂)) (pscale η₃ P₃)) (padd (pscale η₄ P₄) (pC (-e)))

theorem peval_lin4 (η₁ η₂ η₃ η₄ e : F) (P₁ P₂ P₃ P₄ : List F) (t : F) :
    peval (lin4 η₁ η₂ η₃ η₄ e P₁ P₂ P₃ P₄) t =
      η₁ * peval P₁ t + η₂ * peval P₂ t + η₃ * peval P₃ t + η₄ * peval P₄ t - e := by
  simp only [lin4, peval_padd, peval_pscale, peval_pC]; grind

theorem degLe_scale_zero (q : List F) : DegLe (pscale 0 q) 0 := fun k _ => by
  rw [coeff_pscale]; grind

/-- If the four polynomials have distinct exact degrees `d₁ > d₂ > d₃ > d₄ ≥ 1`, a nonzero
functional of them minus a constant has exact degree between 1 and `d₁`. -/
theorem lin4_exact {P₁ P₂ P₃ P₄ : List F} {d₁ d₂ d₃ d₄ : Nat} (h₁ : Exact P₁ d₁)
    (h₂ : Exact P₂ d₂) (h₃ : Exact P₃ d₃) (h₄ : Exact P₄ d₄) (h12 : d₂ < d₁) (h23 : d₃ < d₂)
    (h34 : d₄ < d₃) (h4 : 1 ≤ d₄) {η₁ η₂ η₃ η₄ e : F}
    (hη : ¬(η₁ = 0 ∧ η₂ = 0 ∧ η₃ = 0 ∧ η₄ = 0)) :
    ∃ d, 1 ≤ d ∧ d ≤ d₁ ∧ Exact (lin4 η₁ η₂ η₃ η₄ e P₁ P₂ P₃ P₄) d := by
  have hc : DegLe (pC (-e)) 0 := degLe_pC _
  by_cases e1 : η₁ = 0
  · subst e1
    by_cases e2 : η₂ = 0
    · subst e2
      by_cases e3 : η₃ = 0
      · subst e3
        have e4 : η₄ ≠ 0 := fun h => hη ⟨rfl, rfl, rfl, h⟩
        refine ⟨d₄, h4, by omega, ?_⟩
        apply Exact.low_add _ ((h₄.scale e4).add_low hc (by omega)) (m := 0) (by omega)
        exact (((degLe_scale_zero _).add (degLe_scale_zero _)).add (degLe_scale_zero _))
      · refine ⟨d₃, by omega, by omega, ?_⟩
        apply Exact.add_low _ ((h₄.deg.scale η₄).add (hc.mono (Nat.zero_le _))) h34
        exact Exact.low_add ((degLe_scale_zero _).add (degLe_scale_zero _)) (h₃.scale e3)
          (by omega)
    · refine ⟨d₂, by omega, by omega, ?_⟩
      apply Exact.add_low _ ((h₄.deg.scale η₄).add (hc.mono (Nat.zero_le _))) (by omega)
      apply Exact.add_low _ (h₃.deg.scale η₃) h23
      exact Exact.low_add (degLe_scale_zero _) (h₂.scale e2) (by omega)
  · refine ⟨d₁, by omega, Nat.le_refl _, ?_⟩
    apply Exact.add_low _ ((h₄.deg.scale η₄).add (hc.mono (Nat.zero_le _))) (by omega)
    apply Exact.add_low _ (h₃.deg.scale η₃) (by omega)
    exact Exact.add_low (h₁.scale e1) (h₂.deg.scale η₂) h12

end MonsterHash.PolyAlg
