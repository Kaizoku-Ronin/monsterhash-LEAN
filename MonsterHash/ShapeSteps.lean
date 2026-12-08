/-
Theorem J, part 2: affine subspaces through one Feistel step, at every modulus.

A Feistel step is `Round.feistelRound`, (a, b, c, d) ↦ (c, d, a + F₁(c, d), b + F₂(c, d)).
Write L = (a, b) and R = (c, d): the step is (L, R) ↦ (R, L + R + G(R)), with G the fold's
quadratic part (`Shape.lean`).  For every `Modulus p`:

* **Lines** (`line_one_step`): a step maps the line r + t u into a line only if u's right half
  is 0, so that R stays fixed.  Conversely such a line goes to a line (`line_one_step_of`).
* **Hyperplanes** (`hyperplane_one_step`): a step maps the hyperplane h · x = c into a hyperplane
  only if h's left half is 0.  Conversely such a hyperplane goes to one (`hyperplane_one_step_of`).
* **Planes** (`plane_one_step`): if a step maps the plane r + s u + t v (u, v independent) into a
  plane, then the plane is in one of four families (`OneStep`):
  1. R is fixed;
  2. R moves along a line of direction (w₁, w₂) with w₁² = w₂², and the plane contains the
     direction (0, 1, 0, 0);
  3. R moves along the axis c = m, and the plane contains (1, 0, 0, 0);
  4. R moves along the axis d = m, and the plane contains (1, 0, 0, 0).

A plane "maps into a plane" when two independent functionals are constant on its image.  Over
𝔽ₚ these families number p², 2p³ and 2p², which with families 1–4 overlapping only in family 1
gives the 2p³ + 3p² planes the exhaustive search finds at p = 7 and p = 31
(`experiments/invariants`).
-/
import MonsterHash.Shape
import MonsterHash.Round

namespace MonsterHash.Shape
open MonsterHash MonsterHash.Fold MonsterHash.Round

variable {p : Nat} [NeZero p] [Modulus p]

/-! ## Lines, planes and functionals in 𝔽ₚ⁴ -/

/-- The line r + t u. -/
def ln (r u : St p) (t : Fin p) : St p :=
  ⟨r.a + t * u.a, r.b + t * u.b, r.c + t * u.c, r.d + t * u.d⟩

/-- The plane r + s u + t v. -/
def pl (r u v : St p) (s t : Fin p) : St p :=
  ⟨r.a + s * u.a + t * v.a, r.b + s * u.b + t * v.b, r.c + s * u.c + t * v.c,
    r.d + s * u.d + t * v.d⟩

/-- The functional h · x. -/
def dot (h x : St p) : Fin p := h.a * x.a + h.b * x.b + h.c * x.c + h.d * x.d

/-- u ≠ 0. -/
def NZ (u : St p) : Prop := ¬(u.a = 0 ∧ u.b = 0 ∧ u.c = 0 ∧ u.d = 0)

/-- u and v are linearly independent. -/
def Indep (u v : St p) : Prop :=
  ∀ s t : Fin p, s * u.a + t * v.a = 0 → s * u.b + t * v.b = 0 → s * u.c + t * v.c = 0 →
    s * u.d + t * v.d = 0 → s = 0 ∧ t = 0

/-- (1, 0, 0, 0) lies in the span of u and v. -/
def HasA (u v : St p) : Prop :=
  ∃ s t : Fin p, s * u.a + t * v.a = 1 ∧ s * u.b + t * v.b = 0 ∧ s * u.c + t * v.c = 0 ∧
    s * u.d + t * v.d = 0

/-- (0, 1, 0, 0) lies in the span of u and v. -/
def HasB (u v : St p) : Prop :=
  ∃ s t : Fin p, s * u.a + t * v.a = 0 ∧ s * u.b + t * v.b = 1 ∧ s * u.c + t * v.c = 0 ∧
    s * u.d + t * v.d = 0

/-- The planes r + s u + t v that one Feistel step maps onto planes. -/
def OneStep (r u v : St p) : Prop :=
  (u.c = 0 ∧ u.d = 0 ∧ v.c = 0 ∧ v.d = 0) ∨
  (∃ w₁ w₂ : Fin p, w₁ ≠ 0 ∧ w₁ * w₁ = w₂ * w₂ ∧ u.c * w₂ = u.d * w₁ ∧ v.c * w₂ = v.d * w₁ ∧
    HasB u v) ∨
  (r.c = mid p ∧ u.c = 0 ∧ v.c = 0 ∧ HasA u v) ∨
  (r.d = mid p ∧ u.d = 0 ∧ v.d = 0 ∧ HasA u v)

theorem dot_fr (η x : St p) : dot η (feistelRound x) =
    η.a * x.c + η.b * x.d + η.c * (x.a + x.c) + η.d * (x.b + x.d) + gμ η.c η.d x.c x.d := by
  unfold dot feistelRound gμ; dsimp only; grind

theorem pl_swap (r u v : St p) (s t : Fin p) : pl r v u t s = pl r u v s t := by
  simp only [pl, St.mk.injEq]; refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

theorem Indep.swap {u v : St p} (h : Indep u v) : Indep v u := fun s t h1 h2 h3 h4 =>
  (h t s (by grind) (by grind) (by grind) (by grind)).symm

theorem HasA.swap {u v : St p} (h : HasA v u) : HasA u v := by
  obtain ⟨s, t, h1, h2, h3, h4⟩ := h
  exact ⟨t, s, by grind, by grind, by grind, by grind⟩

theorem HasB.swap {u v : St p} (h : HasB v u) : HasB u v := by
  obtain ⟨s, t, h1, h2, h3, h4⟩ := h
  exact ⟨t, s, by grind, by grind, by grind, by grind⟩

theorem OneStep.swap {r u v : St p} (h : OneStep r v u) : OneStep r u v := by
  rcases h with ⟨h1, h2, h3, h4⟩ | ⟨w₁, w₂, h0, h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ |
    ⟨h1, h2, h3, h4⟩
  · exact Or.inl ⟨h3, h4, h1, h2⟩
  · exact Or.inr (Or.inl ⟨w₁, w₂, h0, h1, h3, h2, h4.swap⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨h1, h3, h2, h4.swap⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨h1, h3, h2, h4.swap⟩))

/-- Eliminating the line parameter: if f is affine and f = s₁ + τ w₁, g = s₂ + τ w₂ along the
line with w₁ ≠ 0, then g is affine. -/
theorem aff_transfer {f g : Fin p → Fin p} {s₁ s₂ w₁ w₂ : Fin p} (hw : w₁ ≠ 0)
    (hf : AffAlong f) (h : ∀ t, ∃ τ, f t = s₁ + τ * w₁ ∧ g t = s₂ + τ * w₂) : AffAlong g := by
  obtain ⟨α, β, hf⟩ := hf
  apply AffAlong.of_mul hw
  refine ⟨w₁ * s₂ + (α - s₁) * w₂, β * w₂, fun t => ?_⟩
  obtain ⟨τ, h1, h2⟩ := h t
  have e := hf t
  dsimp only
  rw [h2]
  have hτ : τ * w₁ = α + t * β - s₁ := by rw [← e]; grind
  calc w₁ * (s₂ + τ * w₂) = w₁ * s₂ + (τ * w₁) * w₂ := by grind
    _ = _ := by rw [hτ]; grind

/-! ## Lines -/

/-- **Theorem J2 (lines).**  A Feistel step maps the line r + t u into a line s + τ w only if
the line's right half is fixed. -/
theorem line_one_step {r u s w : St p} (h : ∀ t, ∃ τ, feistelRound (ln r u t) = ln s w τ) :
    u.c = 0 ∧ u.d = 0 := by
  apply Classical.byContradiction
  intro hR
  have hc : ∀ t, ∃ τ, r.c + t * u.c = s.a + τ * w.a ∧ r.d + t * u.d = s.b + τ * w.b ∧
      r.a + t * u.a + (bsFold (r.c + t * u.c) (r.d + t * u.d)).1 = s.c + τ * w.c ∧
      r.b + t * u.b + (bsFold (r.c + t * u.c) (r.d + t * u.d)).2 = s.d + τ * w.d := by
    intro t
    obtain ⟨τ, hτ⟩ := h t
    simp only [feistelRound, ln, St.mk.injEq] at hτ
    exact ⟨τ, hτ⟩
  -- from the affine image coordinates, G is affine along the right half's line
  have conv : AffAlong (fun t => r.a + t * u.a + (bsFold (r.c + t * u.c) (r.d + t * u.d)).1) →
      AffAlong (fun t => r.b + t * u.b + (bsFold (r.c + t * u.c) (r.d + t * u.d)).2) → False := by
    intro h1 h2
    obtain ⟨α₁, β₁, h1⟩ := h1
    obtain ⟨α₂, β₂, h2⟩ := h2
    apply G_not_affine (x₀ := r.c) (y₀ := r.d) hR
    · refine ⟨α₁ - r.a - r.c, β₁ - u.a - u.c, fun t => ?_⟩
      have := h1 t; dsimp only at this ⊢; unfold gμ; grind
    · refine ⟨α₂ - r.b - r.d, β₂ - u.b - u.d, fun t => ?_⟩
      have := h2 t; dsimp only at this ⊢; unfold gμ; grind
  by_cases hwa : w.a = 0
  · by_cases hwb : w.b = 0
    · apply hR
      obtain ⟨τ₀, h0, h0', -, -⟩ := hc 0
      obtain ⟨τ₁, h1, h1', -, -⟩ := hc 1
      rw [hwa] at h0 h1
      rw [hwb] at h0' h1'
      constructor <;> grind
    · exact conv
        (aff_transfer hwb ⟨r.d, u.d, fun t => rfl⟩ (fun t => by
          obtain ⟨τ, -, a2, a3, -⟩ := hc t; exact ⟨τ, a2, a3⟩))
        (aff_transfer hwb ⟨r.d, u.d, fun t => rfl⟩ (fun t => by
          obtain ⟨τ, -, a2, -, a4⟩ := hc t; exact ⟨τ, a2, a4⟩))
  · exact conv
      (aff_transfer hwa ⟨r.c, u.c, fun t => rfl⟩ (fun t => by
        obtain ⟨τ, a1, -, a3, -⟩ := hc t; exact ⟨τ, a1, a3⟩))
      (aff_transfer hwa ⟨r.c, u.c, fun t => rfl⟩ (fun t => by
        obtain ⟨τ, a1, -, -, a4⟩ := hc t; exact ⟨τ, a1, a4⟩))

/-- **Theorem J2 (lines, converse).**  A line with fixed right half goes to a line. -/
theorem line_one_step_of (r u : St p) (hc : u.c = 0) (hd : u.d = 0) (t : Fin p) :
    feistelRound (ln r u t) = ln (feistelRound r) ⟨0, 0, u.a, u.b⟩ t := by
  simp only [feistelRound, ln, St.mk.injEq, hc, hd]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

/-! ## Hyperplanes -/

/-- **Theorem J2 (hyperplanes).**  A Feistel step maps the hyperplane h · x = c into a hyperplane
h' · y = c' only if h's left half is 0. -/
theorem hyperplane_one_step {h h' : St p} {c c' : Fin p} (hh' : NZ h')
    (H : ∀ x, dot h x = c → dot h' (feistelRound x) = c') : h.a = 0 ∧ h.b = 0 := by
  apply Classical.byContradiction
  intro hL
  -- a point of the hyperplane above every right half (y₁, y₂)
  obtain ⟨L₁, L₂, κ, hpt, hκ⟩ : ∃ (L₁ L₂ : Fin p → Fin p → Fin p) (κ : Fin p),
      (∀ y₁ y₂, dot h ⟨L₁ y₁ y₂, L₂ y₁ y₂, y₁, y₂⟩ = c) ∧
      (∀ y₁ y₂, h'.c * L₁ y₁ y₂ + h'.d * L₂ y₁ y₂ = κ * (c - h.c * y₁ - h.d * y₂)) := by
    by_cases ha : h.a = 0
    · have hb : h.b ≠ 0 := fun hb => hL ⟨ha, hb⟩
      obtain ⟨δ, hδ⟩ := solve hb 1
      refine ⟨fun _ _ => 0, fun y₁ y₂ => δ * (c - h.c * y₁ - h.d * y₂), h'.d * δ,
        fun y₁ y₂ => ?_, fun y₁ y₂ => by grind⟩
      unfold dot; dsimp only; rw [ha]
      calc 0 * 0 + h.b * (δ * (c - h.c * y₁ - h.d * y₂)) + h.c * y₁ + h.d * y₂
          = (h.b * δ) * (c - h.c * y₁ - h.d * y₂) + h.c * y₁ + h.d * y₂ := by grind
        _ = c := by rw [hδ]; grind
    · obtain ⟨δ, hδ⟩ := solve ha 1
      refine ⟨fun y₁ y₂ => δ * (c - h.c * y₁ - h.d * y₂), fun _ _ => 0, h'.c * δ,
        fun y₁ y₂ => ?_, fun y₁ y₂ => by grind⟩
      unfold dot; dsimp only
      calc h.a * (δ * (c - h.c * y₁ - h.d * y₂)) + h.b * 0 + h.c * y₁ + h.d * y₂
          = (h.a * δ) * (c - h.c * y₁ - h.d * y₂) + h.c * y₁ + h.d * y₂ := by grind
        _ = c := by rw [hδ]; grind
  have hval : ∀ y₁ y₂, h'.a * y₁ + h'.b * y₂ + h'.c * (L₁ y₁ y₂ + y₁) + h'.d * (L₂ y₁ y₂ + y₂) +
      gμ h'.c h'.d y₁ y₂ = c' := by
    intro y₁ y₂
    have e := H _ (hpt y₁ y₂)
    rw [dot_fr] at e
    exact e
  -- so μ · G is affine on 𝔽ₚ², with μ = h''s right half
  obtain ⟨hc', hd'⟩ := gμ_affine_plane (μ₁ := h'.c) (μ₂ := h'.d) (α := c' - κ * c)
    (β₁ := κ * h.c - h'.a - h'.c) (β₂ := κ * h.d - h'.b - h'.d) (fun y₁ y₂ => by
      have e := hval y₁ y₂
      have k := hκ y₁ y₂
      grind)
  -- then h' · y = h'.a y₁ + h'.b y₂ is constant on 𝔽ₚ², so h' = 0
  have hz : ∀ y₁ y₂, h'.a * y₁ + h'.b * y₂ = c' := by
    intro y₁ y₂
    have e := hval y₁ y₂
    rw [hc', hd'] at e
    unfold gμ at e
    grind
  have z0 := hz 0 0
  have z1 := hz 1 0
  have z2 := hz 0 1
  exact hh' ⟨by grind, by grind, hc', hd'⟩

/-- **Theorem J2 (hyperplanes, converse).** -/
theorem hyperplane_one_step_of {h : St p} {c : Fin p} (ha : h.a = 0) (hb : h.b = 0) (x : St p)
    (hx : dot h x = c) : dot ⟨h.c, h.d, 0, 0⟩ (feistelRound x) = c := by
  unfold dot at hx ⊢
  simp only [feistelRound]
  rw [ha, hb] at hx
  grind

/-! ## Planes -/

/-- If the plane's right halves cover 𝔽ₚ², every functional constant on its image is zero. -/
theorem plane_full {r u v θ : St p} {e : Fin p} (hD : u.c * v.d - u.d * v.c ≠ 0)
    (H : ∀ s t, dot θ (feistelRound (pl r u v s t)) = e) :
    θ.a = 0 ∧ θ.b = 0 ∧ θ.c = 0 ∧ θ.d = 0 := by
  obtain ⟨δ, hδ⟩ := solve hD 1
  -- the parameters above (y₁, y₂)
  have hR : ∀ y₁ y₂,
      (pl r u v (δ * (v.d * (y₁ - r.c) - v.c * (y₂ - r.d)))
        (δ * (u.c * (y₂ - r.d) - u.d * (y₁ - r.c)))).c = y₁ ∧
      (pl r u v (δ * (v.d * (y₁ - r.c) - v.c * (y₂ - r.d)))
        (δ * (u.c * (y₂ - r.d) - u.d * (y₁ - r.c)))).d = y₂ := by
    intro y₁ y₂
    simp only [pl]
    constructor
    · calc r.c + δ * (v.d * (y₁ - r.c) - v.c * (y₂ - r.d)) * u.c +
            δ * (u.c * (y₂ - r.d) - u.d * (y₁ - r.c)) * v.c
          = r.c + ((u.c * v.d - u.d * v.c) * δ) * (y₁ - r.c) := by grind
        _ = y₁ := by rw [hδ]; grind
    · calc r.d + δ * (v.d * (y₁ - r.c) - v.c * (y₂ - r.d)) * u.d +
            δ * (u.c * (y₂ - r.d) - u.d * (y₁ - r.c)) * v.d
          = r.d + ((u.c * v.d - u.d * v.c) * δ) * (y₂ - r.d) := by grind
        _ = y₂ := by rw [hδ]; grind
  have hval : ∀ y₁ y₂, θ.a * y₁ + θ.b * y₂ +
      θ.c * (r.a + δ * (v.d * (y₁ - r.c) - v.c * (y₂ - r.d)) * u.a +
        δ * (u.c * (y₂ - r.d) - u.d * (y₁ - r.c)) * v.a + y₁) +
      θ.d * (r.b + δ * (v.d * (y₁ - r.c) - v.c * (y₂ - r.d)) * u.b +
        δ * (u.c * (y₂ - r.d) - u.d * (y₁ - r.c)) * v.b + y₂) +
      gμ θ.c θ.d y₁ y₂ = e := by
    intro y₁ y₂
    have e0 := H (δ * (v.d * (y₁ - r.c) - v.c * (y₂ - r.d)))
      (δ * (u.c * (y₂ - r.d) - u.d * (y₁ - r.c)))
    rw [dot_fr, (hR y₁ y₂).1, (hR y₁ y₂).2] at e0
    simp only [pl] at e0
    exact e0
  obtain ⟨hc, hd⟩ := gμ_affine_plane (μ₁ := θ.c) (μ₂ := θ.d)
    (α := e - θ.c * (r.a + δ * (u.a * (v.c * r.d - v.d * r.c) + v.a * (u.d * r.c - u.c * r.d))) -
      θ.d * (r.b + δ * (u.b * (v.c * r.d - v.d * r.c) + v.b * (u.d * r.c - u.c * r.d))))
    (β₁ := -θ.a - θ.c * (δ * (u.a * v.d - v.a * u.d) + 1) - θ.d * (δ * (u.b * v.d - v.b * u.d)))
    (β₂ := -θ.b - θ.c * (δ * (v.a * u.c - u.a * v.c)) - θ.d * (δ * (v.b * u.c - u.b * v.c) + 1))
    (fun y₁ y₂ => by have := hval y₁ y₂; grind)
  have hz : ∀ y₁ y₂, θ.a * y₁ + θ.b * y₂ = e := by
    intro y₁ y₂
    have e0 := hval y₁ y₂
    rw [hc, hd] at e0
    unfold gμ at e0
    grind
  have z0 := hz 0 0
  have z1 := hz 1 0
  have z2 := hz 0 1
  exact ⟨by grind, by grind, hc, hd⟩

/-- Two functionals that see only the left half and both vanish on the nonzero direction
(u.c, u.d) are dependent. -/
theorem not_indep_perp {η ζ u : St p} (hu : ¬(u.c = 0 ∧ u.d = 0))
    (hη : η.c = 0 ∧ η.d = 0) (hζ : ζ.c = 0 ∧ ζ.d = 0)
    (h1 : η.a * u.c + η.b * u.d = 0) (h2 : ζ.a * u.c + ζ.b * u.d = 0) : ¬Indep η ζ := by
  intro hi
  have hx : η.a * ζ.b - η.b * ζ.a = 0 := by
    by_cases huc : u.c = 0
    · have hud : u.d ≠ 0 := fun h => hu ⟨huc, h⟩
      apply cancelL hud
      rw [huc] at h1 h2
      grind
    · apply cancelL huc
      grind
  obtain ⟨hb1, hb2⟩ := hi ζ.b (-η.b) (by grind) (by grind) (by rw [hη.1, hζ.1]; grind)
    (by rw [hη.2, hζ.2]; grind)
  obtain ⟨ha1, ha2⟩ := hi ζ.a (-η.a) (by grind) (by grind) (by rw [hη.1, hζ.1]; grind)
    (by rw [hη.2, hζ.2]; grind)
  have := hi 1 0 (by grind) (by grind) (by rw [hη.1, hζ.1]; grind) (by rw [hη.2, hζ.2]; grind)
  exact one_ne this.1

/-- Planes whose right halves move along a line. -/
theorem plane_line {r u v η ζ : St p} {e₁ e₂ : Fin p} (huv : Indep u v) (hηζ : Indep η ζ)
    (hu : ¬(u.c = 0 ∧ u.d = 0)) (hD : u.c * v.d = u.d * v.c)
    (H : ∀ s t, dot η (feistelRound (pl r u v s t)) = e₁ ∧
      dot ζ (feistelRound (pl r u v s t)) = e₂) :
    OneStep r u v := by
  -- v's right half is l times u's
  obtain ⟨l, hlc, hld⟩ : ∃ l : Fin p, v.c = l * u.c ∧ v.d = l * u.d := by
    by_cases huc : u.c = 0
    · have hud : u.d ≠ 0 := fun h => hu ⟨huc, h⟩
      obtain ⟨δ, hδ⟩ := solve hud 1
      refine ⟨δ * v.d, ?_, ?_⟩
      · rw [huc] at hD
        have : u.d * v.c = 0 := by grind
        rw [cancelL hud this, huc]; grind
      · calc v.d = (u.d * δ) * v.d := by rw [hδ]; grind
          _ = δ * v.d * u.d := by grind
    · obtain ⟨δ, hδ⟩ := solve huc 1
      refine ⟨δ * v.c, ?_, ?_⟩
      · calc v.c = (u.c * δ) * v.c := by rw [hδ]; grind
          _ = δ * v.c * u.c := by grind
      · calc v.d = (u.c * δ) * v.d := by rw [hδ]; grind
          _ = δ * (u.c * v.d) := by grind
          _ = δ * (u.d * v.c) := by rw [hD]
          _ = δ * v.c * u.d := by grind
  -- e = v - l u has no right half and a nonzero left half
  have he : ¬(v.a - l * u.a = 0 ∧ v.b - l * u.b = 0) := by
    rintro ⟨h1, h2⟩
    have := huv l (-1) (by grind) (by grind) (by rw [hlc]; grind) (by rw [hld]; grind)
    exact neg_one_ne this.2
  -- what a functional constant on the image says
  have hθ : ∀ (θ : St p) (e : Fin p), (∀ s t, dot θ (feistelRound (pl r u v s t)) = e) →
      θ.c * (v.a - l * u.a) + θ.d * (v.b - l * u.b) = 0 ∧
      AffAlong (fun σ => gμ θ.c θ.d (r.c + σ * u.c) (r.d + σ * u.d)) ∧
      (θ.c = 0 ∧ θ.d = 0 → θ.a * u.c + θ.b * u.d = 0) := by
    intro θ e Hθ
    have expand : ∀ σ t, θ.a * (r.c + σ * u.c) + θ.b * (r.d + σ * u.d) +
        θ.c * (r.a + σ * u.a + t * (v.a - l * u.a) + (r.c + σ * u.c)) +
        θ.d * (r.b + σ * u.b + t * (v.b - l * u.b) + (r.d + σ * u.d)) +
        gμ θ.c θ.d (r.c + σ * u.c) (r.d + σ * u.d) = e := by
      intro σ t
      have e0 := Hθ (σ - l * t) t
      rw [dot_fr] at e0
      have h1 : (pl r u v (σ - l * t) t).c = r.c + σ * u.c := by
        simp only [pl]; rw [hlc]; grind
      have h2 : (pl r u v (σ - l * t) t).d = r.d + σ * u.d := by
        simp only [pl]; rw [hld]; grind
      rw [h1, h2] at e0
      simp only [pl] at e0
      rw [← e0]
      grind
    refine ⟨?_, ?_, ?_⟩
    · have e0 := expand 0 0
      have e1 := expand 0 1
      grind
    · refine ⟨e - θ.a * r.c - θ.b * r.d - θ.c * (r.a + r.c) - θ.d * (r.b + r.d),
        -(θ.a * u.c + θ.b * u.d + θ.c * (u.a + u.c) + θ.d * (u.b + u.d)), fun σ => ?_⟩
      have e0 := expand σ 0
      dsimp only
      grind
    · rintro ⟨hc, hd⟩
      have e0 := expand 0 0
      have e1 := expand 1 0
      rw [hc, hd] at e0 e1
      unfold gμ at e0 e1
      grind
  obtain ⟨E1η, G2η, Cη⟩ := hθ η e₁ (fun s t => (H s t).1)
  obtain ⟨E1ζ, G2ζ, Cζ⟩ := hθ ζ e₂ (fun s t => (H s t).2)
  -- a functional with a nonzero right half decides the family (Theorem J1)
  have key : ∀ θ : St p, ¬(θ.c = 0 ∧ θ.d = 0) →
      θ.c * (v.a - l * u.a) + θ.d * (v.b - l * u.b) = 0 →
      AffAlong (fun σ => gμ θ.c θ.d (r.c + σ * u.c) (r.d + σ * u.d)) → OneStep r u v := by
    intro θ hθR hE1 hG2
    rcases affine_iff_of hθR hu hG2 with ⟨hd, hsq⟩ | ⟨hc, hax⟩
    · -- θ.d = 0: the plane contains (0, 1, 0, 0); R moves in direction (1, ±1)
      have hθc : θ.c ≠ 0 := fun h => hθR ⟨h, hd⟩
      rw [hd] at hE1
      have hea : v.a - l * u.a = 0 := cancelL hθc (by grind)
      have heb : v.b - l * u.b ≠ 0 := fun h => he ⟨hea, h⟩
      obtain ⟨κ, hκ⟩ := solve heb 1
      have huc : u.c ≠ 0 := by
        intro h0
        apply hu
        refine ⟨h0, ?_⟩
        rw [h0] at hsq
        have : u.d * u.d = 0 := by grind
        exact (domL this).elim id id
      right; left
      refine ⟨u.c, u.d, huc, hsq, by grind, by rw [hlc, hld]; grind, -(κ * l), κ, ?_, ?_, ?_, ?_⟩
      · grind
      · grind
      · rw [hlc]; grind
      · rw [hld]; grind
    · -- θ.c = 0: the plane contains (1, 0, 0, 0); R moves along an axis
      have hθd : θ.d ≠ 0 := fun h => hθR ⟨hc, h⟩
      rw [hc] at hE1
      have heb : v.b - l * u.b = 0 := cancelL hθd (by grind)
      have hea : v.a - l * u.a ≠ 0 := fun h => he ⟨h, heb⟩
      obtain ⟨κ, hκ⟩ := solve hea 1
      have hasA : HasA u v :=
        ⟨-(κ * l), κ, by grind, by grind, by rw [hlc]; grind, by rw [hld]; grind⟩
      rcases hax with ⟨h0, hrc⟩ | ⟨h0, hrd⟩
      · right; right; left
        exact ⟨hrc, h0, by rw [hlc, h0]; grind, hasA⟩
      · right; right; right
        exact ⟨hrd, h0, by rw [hld, h0]; grind, hasA⟩
  by_cases hη : η.c = 0 ∧ η.d = 0
  · by_cases hζ : ζ.c = 0 ∧ ζ.d = 0
    · exact absurd hηζ (not_indep_perp hu hη hζ (Cη hη) (Cζ hζ))
    · exact key ζ hζ E1ζ G2ζ
  · exact key η hη E1η G2η

/-- **Theorem J2 (planes).**  If one Feistel step maps the plane r + s u + t v (u, v
independent) into a plane, that is if two independent functionals are constant on its image,
then the plane is in one of the four families of `OneStep`. -/
theorem plane_one_step {r u v η ζ : St p} {e₁ e₂ : Fin p} (huv : Indep u v) (hηζ : Indep η ζ)
    (H : ∀ s t, dot η (feistelRound (pl r u v s t)) = e₁ ∧
      dot ζ (feistelRound (pl r u v s t)) = e₂) :
    OneStep r u v := by
  by_cases h0 : u.c = 0 ∧ u.d = 0 ∧ v.c = 0 ∧ v.d = 0
  · exact Or.inl h0
  by_cases hD : u.c * v.d - u.d * v.c = 0
  · by_cases hu : u.c = 0 ∧ u.d = 0
    · have hv : ¬(v.c = 0 ∧ v.d = 0) := fun hv => h0 ⟨hu.1, hu.2, hv.1, hv.2⟩
      have := plane_line (r := r) (u := v) (v := u) huv.swap hηζ hv (by grind)
        (fun s t => by rw [pl_swap]; exact H t s)
      exact this.swap
    · exact plane_line huv hηζ hu (by grind) H
  · exfalso
    obtain ⟨h1, h2, h3, h4⟩ := plane_full hD (fun s t => (H s t).1)
    have := hηζ 1 0 (by rw [h1]; grind) (by rw [h2]; grind) (by rw [h3]; grind)
      (by rw [h4]; grind)
    exact one_ne this.1

/-! ## Two steps: the surviving plane -/

theorem fold_snd_mid (x : Fin p) : (bsFold x (mid p)).2 = mid p := by
  rw [bsFold_snd, ctr_mid]; grind

/-- **Theorem J3 (the plane that survives two steps).**  Two Feistel steps map the plane
b = 0, d = m onto the plane b = m, d = -1. -/
theorem two_steps_plane (a c : Fin p) :
    (feistelRound (feistelRound ⟨a, 0, c, mid p⟩)).b = mid p ∧
    (feistelRound (feistelRound ⟨a, 0, c, mid p⟩)).d = -1 := by
  have hz : (0 : Fin p) + mid p = mid p := by grind
  simp only [feistelRound, fold_snd_mid, hz]
  constructor
  · grind
  · have := (Modulus.good (p := p)).two_mul_half
    unfold mid
    grind

end MonsterHash.Shape
