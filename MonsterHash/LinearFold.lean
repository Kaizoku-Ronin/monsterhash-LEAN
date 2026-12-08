/-
The fold's first-word linear approximations, exactly.

The fold's first output word `F₁(x, y) = |x-m|² - |y-m|² + x` is a quadratic polynomial
(the absolute values disappear under squaring), so every linear approximation that reads
only that word has an exactly computable distribution.  For every odd prime `p`, every
`w ≠ 0` and every input mask `(u₁, u₂)`, the value

    approx(x, y) = w·F₁(x, y) - u₁x - u₂y

equals one particular `t₀` for exactly `2p - 1` inputs and every other value for exactly
`p - 1` inputs (`first_word_exact`).

In character terms (not formalized: core Lean has no complex numbers) this gives
`Σ_{x,y} ω^approx(x,y) = p·ω^t₀`, so the correlation has size exactly `1/p` for every
such mask: the average size of a random two-word map's correlations, and the
measured floor of the fold's correlation table.

Proof.  With `X = x - m`, `Y = y - m`, `2wk = 1`, `α = (w - u₁)k`, `β = u₂k`:
    approx = w·A·B + c₀,   A = (X + α) - (Y + β),   B = (X + α) + (Y + β),
and `(x, y) ↦ (A, B)` is a bijection (`pt` is its inverse).  `A·B = s` has `p - 1`
solutions when `s ≠ 0` (any `A ≠ 0`, then `B = s/A`) and `2p - 1` when `s = 0`
(`A = 0` with any `B`, or `B = 0` with `A ≠ 0`).
-/
import MonsterHash.Preimage

namespace MonsterHash.LinearFold
open MonsterHash MonsterHash.Fold MonsterHash.RightPairs MonsterHash.Preimage

variable {p : Nat} [NeZero p]

/-- The value of the approximation `w·F₁(x, y) - u₁x - u₂y`. -/
def approx (w u₁ u₂ : Fin p) (z : Fin p × Fin p) : Fin p :=
  w * (bsFold z.1 z.2).1 - u₁ * z.1 - u₂ * z.2

/-! ## Arithmetic in `𝔽ₚ` -/

/-- `x⁻¹ = x^(p-2)`. -/
def inv (x : Fin p) : Fin p := x ^ (p - 2)

theorem mul_inv (hpr : IsPrime p) {x : Fin p} (hx : x ≠ 0) : x * inv x = 1 := by
  have h := fermat hpr hx
  have e : p - 1 = (p - 2) + 1 := by have := hpr.1; omega
  rw [e, pow_succ'] at h
  unfold inv; grind

/-- `(p + 1)/2`, the inverse of 2. -/
def i2 (p : Nat) [NeZero p] : Fin p := Fin.ofNat p ((p + 1) / 2)

theorem two_mul_i2 (hodd : p % 2 = 1) : 2 * i2 p = 1 := by
  have h : Fin.ofNat p ((p + 1) / 2 + (p + 1) / 2) = 1 := by
    have : (p + 1) / 2 + (p + 1) / 2 = p + 1 := by omega
    rw [this, ofNat_add, ofNat_self, ofNat_one]; grind
  rw [ofNat_add] at h
  unfold i2; grind

/-- `m = p // 2` as a residue. -/
def mm (p : Nat) [NeZero p] : Fin p := Fin.ofNat p (p / 2)

theorem atMost_nonzero : AtMost (fun a : Fin p => a ≠ 0) (p - 1) := by
  intro l hl hall
  have := hl.length_le_of_subset (l₂ := nonzeros p) (fun x hx => mem_nonzeros.2 (hall x hx))
  rwa [nonzeros_length] at this

omit [NeZero p] in
theorem atMost_all [NeZero p] : AtMost (fun _ : Fin p => True) p := by
  intro l hl _
  have := hl.length_le_of_subset (l₂ := List.finRange p) (fun x _ => List.mem_finRange x)
  rwa [List.length_finRange] at this

/-! ## The change of variables -/

section Coords
variable (w u₁ u₂ : Fin p)

/-- `k` with `2wk = 1`. -/
def kk : Fin p := i2 p * inv w
def al : Fin p := (w - u₁) * kk w
def be : Fin p := u₂ * kk w

def A (z : Fin p × Fin p) : Fin p := (ctr z.1 + al w u₁) - (ctr z.2 + be w u₂)
def B (z : Fin p × Fin p) : Fin p := (ctr z.1 + al w u₁) + (ctr z.2 + be w u₂)

/-- The value `t₀` taken `2p - 1` times. -/
def c0 : Fin p :=
  -(w * al w u₁ * al w u₁) + w * be w u₂ * be w u₂ + (w - u₁ - u₂) * mm p

/-- The input with coordinates `(A, B) = (a, b)`. -/
def pt (a b : Fin p) : Fin p × Fin p :=
  ((a + b) * i2 p - al w u₁ + mm p, (b - a) * i2 p - be w u₂ + mm p)

end Coords

section Facts
variable (hpr : IsPrime p) (hodd : p % 2 = 1) {w : Fin p} (hw : w ≠ 0) (u₁ u₂ : Fin p)
include hpr hodd hw

theorem two_w_k : 2 * w * kk w = 1 := by
  have h1 := mul_inv hpr hw
  have h2 := two_mul_i2 (p := p) hodd
  unfold kk; grind

omit hpr hw in
theorem A_pt (a b : Fin p) : A w u₁ u₂ (pt w u₁ u₂ a b) = a := by
  have h2 := two_mul_i2 (p := p) hodd
  unfold A pt ctr mm; grind

omit hpr hw in
theorem B_pt (a b : Fin p) : B w u₁ u₂ (pt w u₁ u₂ a b) = b := by
  have h2 := two_mul_i2 (p := p) hodd
  unfold B pt ctr mm; grind

omit hpr hw in
theorem pt_AB (z : Fin p × Fin p) : pt w u₁ u₂ (A w u₁ u₂ z) (B w u₁ u₂ z) = z := by
  have h2 := two_mul_i2 (p := p) hodd
  obtain ⟨x, y⟩ := z
  unfold A B pt ctr mm
  apply Prod.ext <;> simp only <;> grind

omit hpr hw in
theorem AB_inj {z z' : Fin p × Fin p} (ha : A w u₁ u₂ z = A w u₁ u₂ z')
    (hb : B w u₁ u₂ z = B w u₁ u₂ z') : z = z' := by
  rw [← pt_AB hodd u₁ u₂ z, ← pt_AB hodd u₁ u₂ z', ha, hb]

/-- `approx = w·A·B + c₀`. -/
theorem approx_eq (z : Fin p × Fin p) :
    approx w u₁ u₂ z = w * A w u₁ u₂ z * B w u₁ u₂ z + c0 w u₁ u₂ := by
  have hk := two_w_k hpr hodd hw
  obtain ⟨x, y⟩ := z
  unfold approx A B c0 al be
  rw [bsFold_fst]
  unfold ctr mm
  generalize kk w = k at hk ⊢
  generalize Fin.ofNat p (p / 2) = m
  grind

/-- `approx = t` exactly when `A·B = w⁻¹(t - c₀)`. -/
theorem approx_iff (t : Fin p) (z : Fin p × Fin p) :
    approx w u₁ u₂ z = t ↔ A w u₁ u₂ z * B w u₁ u₂ z = inv w * (t - c0 w u₁ u₂) := by
  have hi := mul_inv hpr hw
  rw [approx_eq hpr hodd hw]
  constructor
  · intro h; rw [← h]; grind
  · intro h
    have : w * (A w u₁ u₂ z * B w u₁ u₂ z) = w * (inv w * (t - c0 w u₁ u₂)) := by rw [h]
    grind

end Facts

/-! ## The count -/

/-- **The fold's first-word approximations, exactly.**  For every odd prime `p`, every
`w ≠ 0` and every input mask `(u₁, u₂)`: the value `c₀` is taken by exactly `2p - 1`
inputs, and every other value by exactly `p - 1` inputs.  Each count is stated as an
upper bound (`AtMost`) together with a duplicate-free list of solutions that long. -/
theorem first_word_exact (hpr : IsPrime p) (hodd : p % 2 = 1) {w : Fin p} (hw : w ≠ 0)
    (u₁ u₂ : Fin p) :
    (AtMost (fun z => approx w u₁ u₂ z = c0 w u₁ u₂) (2 * p - 1) ∧
      ∃ L : List (Fin p × Fin p), L.Nodup ∧ L.length = 2 * p - 1 ∧
        ∀ z ∈ L, approx w u₁ u₂ z = c0 w u₁ u₂) ∧
    ∀ t, t ≠ c0 w u₁ u₂ →
      (AtMost (fun z => approx w u₁ u₂ z = t) (p - 1) ∧
        ∃ L : List (Fin p × Fin p), L.Nodup ∧ L.length = p - 1 ∧
          ∀ z ∈ L, approx w u₁ u₂ z = t) := by
  have hi := mul_inv hpr hw
  have hp1 : 1 ≤ p := by have := hpr.1; omega
  have iff := approx_iff hpr hodd hw u₁ u₂
  -- the change of variables and its inverse
  have hA : ∀ a b, A w u₁ u₂ (pt w u₁ u₂ a b) = a := A_pt hodd u₁ u₂
  have hB : ∀ a b, B w u₁ u₂ (pt w u₁ u₂ a b) = b := B_pt hodd u₁ u₂
  have hinj : ∀ z z', A w u₁ u₂ z = A w u₁ u₂ z' → B w u₁ u₂ z = B w u₁ u₂ z' → z = z' :=
    fun z z' => AB_inj hodd u₁ u₂
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · -- at most 2p - 1 inputs give c₀: A = 0 (B free), or A ≠ 0 and B = 0
    have zero_iff : ∀ z, approx w u₁ u₂ z = c0 w u₁ u₂ ↔ A w u₁ u₂ z * B w u₁ u₂ z = 0 := by
      intro z; rw [iff]; constructor <;> intro h <;> grind
    refine (atMost_split (fun z => A w u₁ u₂ z = 0) (a := p) (b := p - 1) ?_ ?_).le (by omega)
    · apply AtMost.of_inj (fun z => B w u₁ u₂ z) atMost_all (fun _ _ => trivial)
      intro z z' hz hz' h
      exact hinj z z' (hz.2.trans hz'.2.symm) h
    · apply AtMost.of_inj (fun z => A w u₁ u₂ z) atMost_nonzero (fun z hz => hz.2)
      intro z z' hz hz' h
      have b0 : B w u₁ u₂ z = 0 := ((mul_eq_zero_of_prime hpr ((zero_iff z).1 hz.1)).resolve_left hz.2)
      have b0' : B w u₁ u₂ z' = 0 :=
        ((mul_eq_zero_of_prime hpr ((zero_iff z').1 hz'.1)).resolve_left hz'.2)
      exact hinj z z' h (b0.trans b0'.symm)
  · -- and here they are: A = 0 with every B, then B = 0 with every A ≠ 0
    refine ⟨(List.finRange p).map (fun b => pt w u₁ u₂ 0 b) ++ (nonzeros p).map (fun a => pt w u₁ u₂ a 0),
      ?_, ?_, ?_⟩
    · rw [List.nodup_append]
      refine ⟨?_, ?_, ?_⟩
      · exact nodup_map_of_inj _ _ (List.nodup_finRange p)
          (fun b _ b' _ h => by rw [← hB 0 b, ← hB 0 b', h])
      · exact nodup_map_of_inj _ _ nonzeros_nodup
          (fun a _ a' _ h => by rw [← hA a 0, ← hA a' 0, h])
      · intro x hx y hy hxy
        rw [List.mem_map] at hx hy
        obtain ⟨b, _, rfl⟩ := hx
        obtain ⟨a, ha, rfl⟩ := hy
        have := congrArg (A w u₁ u₂) hxy
        rw [hA, hA] at this
        exact (mem_nonzeros.1 ha) this.symm
    · rw [List.length_append, List.length_map, List.length_map, List.length_finRange,
        nonzeros_length]
      omega
    · intro z hz
      rw [iff]
      rw [List.mem_append, List.mem_map, List.mem_map] at hz
      rcases hz with ⟨b, _, rfl⟩ | ⟨a, _, rfl⟩
      · rw [hA, hB]; grind
      · rw [hA, hB]; grind
  · intro t ht
    have hs : inv w * (t - c0 w u₁ u₂) ≠ 0 := by
      intro h0
      apply ht
      have : t - c0 w u₁ u₂ = w * (inv w * (t - c0 w u₁ u₂)) := by grind
      rw [h0] at this; grind
    refine ⟨?_, ?_⟩
    · -- A ≠ 0 fixes B = s/A, and (A, B) fixes the input
      apply AtMost.of_inj (fun z => A w u₁ u₂ z) atMost_nonzero
      · intro z hz h0
        apply hs
        rw [← (iff t z).1 hz]
        show A w u₁ u₂ z * B w u₁ u₂ z = 0
        rw [h0]; grind
      · intro z z' hz hz' h
        have e : A w u₁ u₂ z * B w u₁ u₂ z = A w u₁ u₂ z * B w u₁ u₂ z' := by
          rw [(iff t z).1 hz, h, (iff t z').1 hz']
        have hA0 : A w u₁ u₂ z ≠ 0 := by
          intro h0; apply hs; rw [← (iff t z).1 hz]; show A w u₁ u₂ z * B w u₁ u₂ z = 0; rw [h0]; grind
        have : A w u₁ u₂ z * (B w u₁ u₂ z - B w u₁ u₂ z') = 0 := by grind
        have hb := (mul_eq_zero_of_prime hpr this).resolve_left hA0
        exact hinj z z' h (by grind)
    · refine ⟨(nonzeros p).map (fun a => pt w u₁ u₂ a (inv w * (t - c0 w u₁ u₂) * inv a)), ?_, ?_, ?_⟩
      · exact nodup_map_of_inj _ _ nonzeros_nodup
          (fun a _ a' _ h => by rw [← hA a (inv w * (t - c0 w u₁ u₂) * inv a),
            ← hA a' (inv w * (t - c0 w u₁ u₂) * inv a'), h])
      · rw [List.length_map, nonzeros_length]
      · intro z hz
        rw [List.mem_map] at hz
        obtain ⟨a, ha, rfl⟩ := hz
        rw [iff, hA, hB]
        have := mul_inv hpr (mem_nonzeros.1 ha)
        generalize inv w * (t - c0 w u₁ u₂) = s
        grind

end MonsterHash.LinearFold
