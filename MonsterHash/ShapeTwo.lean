/-
Theorem J, part 3: exactly one plane survives two Feistel steps, at every modulus.

`two_steps_unique`: if two Feistel steps map the plane r + s u + t v (u, v independent) into a
plane, then it is the plane {b = 0, d = m}: r.b = 0, r.d = m, and u, v have b = d = 0.  With
`two_steps_plane` (that plane does survive), this is the two-step result of the exhaustive
search at p = 7 and p = 31, proved for every `Modulus p`.

Proof.  Let η, ζ be independent functionals constant on the image; x is a point of the plane,
y = F(x) and z = F(y).  Write D' = η.c ζ.d - η.d ζ.c.
* D' ≠ 0: then z's right half is an affine function of z's left half, which is y's right half.
  - If the plane contains a direction e with no right half, moving x along e fixes y's left
    half and moves its right half along a line, so G would be affine along that line, which
    Theorem J1 rules out (`two_steps_ldir`).
  - Otherwise the plane's right halves cover 𝔽ₚ².  Restricted to right half (q, m), z.c is a
    quartic in q with leading coefficient 1, while D' z.c is quadratic: so D' = 0
    (`two_steps_full`).
* D' = 0: a combination θ of η, ζ has no right half, so θ.a y.c + θ.b y.d is constant: one step
  already maps the plane into a plane, and Theorem J2 puts it in a family (`two_steps_line`).
  Moving inside the plane along (1, 0, 0, 0) or (0, 1, 0, 0) moves z along an axis-parallel
  line; Theorem J1 on that line pins y's moving coordinate to the centre (`axis_second`,
  `diag_second`).  Families 2 and 3 then contradict themselves, and family 4 forces b = 0.
-/
import MonsterHash.ShapeSteps

namespace MonsterHash.Shape
open MonsterHash MonsterHash.Fold MonsterHash.Round

variable {p : Nat} [NeZero p] [Modulus p]

/-! ## Helpers -/

theorem gμ_lin (μ₁ μ₂ x y : Fin p) : gμ μ₁ μ₂ x y = μ₁ * gμ 1 0 x y + μ₂ * gμ 0 1 x y := by
  unfold gμ; grind

theorem gμ_mid_left (μ y : Fin p) : gμ 0 μ (mid p) y = 0 := by
  rw [gμ_eq, ctr_mid]; grind

theorem gμ_mid_right (μ x : Fin p) : gμ 0 μ x (mid p) = 0 := by
  rw [gμ_eq, ctr_mid]; grind

theorem fr_a (x : St p) : (feistelRound x).a = x.c := rfl
theorem fr_b (x : St p) : (feistelRound x).b = x.d := rfl

theorem cramer {a b c d g₁ g₂ A B : Fin p} (h1 : a * g₁ + b * g₂ = A)
    (h2 : c * g₁ + d * g₂ = B) :
    (a * d - b * c) * g₁ = d * A - b * B ∧ (a * d - b * c) * g₂ = a * B - c * A := by
  rw [← h1, ← h2]; constructor <;> grind

theorem pl_shift (r u v : St p) (s t s₀ t₀ τ : Fin p) :
    pl r u v (s + τ * s₀) (t + τ * t₀) =
      ⟨(pl r u v s t).a + τ * (s₀ * u.a + t₀ * v.a), (pl r u v s t).b + τ * (s₀ * u.b + t₀ * v.b),
        (pl r u v s t).c + τ * (s₀ * u.c + t₀ * v.c),
        (pl r u v s t).d + τ * (s₀ * u.d + t₀ * v.d)⟩ := by
  simp only [pl, St.mk.injEq]; refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

theorem par_of_det {u v : St p} (hu : ¬(u.c = 0 ∧ u.d = 0)) (hD : u.c * v.d = u.d * v.c) :
    ∃ l : Fin p, v.c = l * u.c ∧ v.d = l * u.d := by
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

/-- Independent directions with no right half span the left half. -/
theorem Indep.left {u v : St p} (h : Indep u v) (hc : u.c = 0 ∧ u.d = 0 ∧ v.c = 0 ∧ v.d = 0)
    {θa θb : Fin p} (h1 : θa * u.a + θb * u.b = 0) (h2 : θa * v.a + θb * v.b = 0) :
    θa = 0 ∧ θb = 0 := by
  obtain ⟨huc, hud, hvc, hvd⟩ := hc
  have hC : u.a * v.b - u.b * v.a ≠ 0 := by
    intro hC
    obtain ⟨hb1, hb2⟩ := h v.b (-u.b) (by grind) (by grind) (by rw [huc, hvc]; grind)
      (by rw [hud, hvd]; grind)
    obtain ⟨ha1, ha2⟩ := h v.a (-u.a) (by grind) (by grind) (by rw [huc, hvc]; grind)
      (by rw [hud, hvd]; grind)
    have := h 1 0 (by grind) (by grind) (by rw [huc]; grind) (by rw [hud]; grind)
    exact one_ne this.1
  have e1 : (u.a * v.b - u.b * v.a) * θa = v.b * (θa * u.a + θb * u.b) - u.b * (θa * v.a + θb * v.b) := by
    grind
  have e2 : (u.a * v.b - u.b * v.a) * θb = u.a * (θa * v.a + θb * v.b) - v.a * (θa * u.a + θb * u.b) := by
    grind
  rw [h1, h2] at e1 e2
  exact ⟨cancelL hC (by grind), cancelL hC (by grind)⟩

/-! ## Families after the second step -/

/-- In a plane containing (1, 0, 0, 0), if two steps map it into a plane and a combination θ
with no right half is constant on the image, then y.d = m throughout and the plane's own d is
constant. -/
theorem axis_second {r u v η ζ : St p} {e₁ e₂ θa θb E : Fin p} (hηζ : Indep η ζ)
    (hA : HasA u v) (hθ0 : ¬(θa = 0 ∧ θb = 0))
    (hK : ∀ s t, θa * (feistelRound (pl r u v s t)).c + θb * (feistelRound (pl r u v s t)).d = E)
    (H : ∀ s t, dot η (feistelRound (feistelRound (pl r u v s t))) = e₁ ∧
      dot ζ (feistelRound (feistelRound (pl r u v s t))) = e₂) :
    (∀ s t, (feistelRound (pl r u v s t)).d = mid p) ∧ (∀ s t, (pl r u v s t).d = r.d) := by
  obtain ⟨s₀, t₀, h1, h2, h3, h4⟩ := hA
  have hmove : ∀ s t τ, feistelRound (pl r u v (s + τ * s₀) (t + τ * t₀)) =
      ⟨(feistelRound (pl r u v s t)).a, (feistelRound (pl r u v s t)).b,
        (feistelRound (pl r u v s t)).c + τ, (feistelRound (pl r u v s t)).d⟩ := by
    intro s t τ
    rw [pl_shift, h1, h2, h3, h4]
    have e2 : (pl r u v s t).b + τ * 0 = (pl r u v s t).b := by grind
    have e3 : (pl r u v s t).c + τ * 0 = (pl r u v s t).c := by grind
    have e4 : (pl r u v s t).d + τ * 0 = (pl r u v s t).d := by grind
    rw [e2, e3, e4]
    simp only [feistelRound, St.mk.injEq]
    grind
  have hθa : θa = 0 := by
    have k0 := hK 0 0
    have k1 := hK (0 + 1 * s₀) (0 + 1 * t₀)
    rw [hmove] at k1
    dsimp only at k1
    grind
  have hθb : θb ≠ 0 := fun h => hθ0 ⟨hθa, h⟩
  have hyd : ∀ s t, (feistelRound (pl r u v s t)).d = (feistelRound (pl r u v 0 0)).d := by
    intro s t
    apply eqL hθb
    have k := hK s t
    have k0 := hK 0 0
    rw [hθa] at k k0
    grind
  -- a functional constant on the image with no right half has a = 0
  have hzero : ∀ (φ : St p) (e : Fin p),
      (∀ s t, dot φ (feistelRound (feistelRound (pl r u v s t))) = e) →
      φ.c = 0 ∧ φ.d = 0 → φ.a = 0 := by
    intro φ e Hφ hR
    have k0 := Hφ 0 0
    have k1 := Hφ (0 + 1 * s₀) (0 + 1 * t₀)
    rw [hmove] at k1
    unfold dot at k0 k1
    simp only [fr_a, fr_b] at k0 k1
    rw [hR.1, hR.2] at k0 k1
    grind
  -- a functional with a nonzero right half pins y.d to m (Theorem J1 on a horizontal line)
  have main : ∀ (ω : St p) (e : Fin p),
      (∀ s t, dot ω (feistelRound (feistelRound (pl r u v s t))) = e) →
      ¬(ω.c = 0 ∧ ω.d = 0) →
      (∀ s t, (feistelRound (pl r u v s t)).d = mid p) ∧ (∀ s t, (pl r u v s t).d = r.d) := by
    intro ω e Hω hωR
    have hτ : ∀ τ, ω.a * ((feistelRound (pl r u v 0 0)).c + τ) + ω.b * (feistelRound (pl r u v 0 0)).d +
        ω.c * ((feistelRound (pl r u v 0 0)).a + ((feistelRound (pl r u v 0 0)).c + τ)) +
        ω.d * ((feistelRound (pl r u v 0 0)).b + (feistelRound (pl r u v 0 0)).d) +
        gμ ω.c ω.d ((feistelRound (pl r u v 0 0)).c + τ) (feistelRound (pl r u v 0 0)).d = e := by
      intro τ
      have k := Hω (0 + τ * s₀) (0 + τ * t₀)
      rw [hmove, dot_fr] at k
      exact k
    generalize hy₀ : feistelRound (pl r u v 0 0) = y₀ at hτ
    have hline : AffAlong (fun τ => gμ ω.c ω.d (y₀.c + τ * 1) (y₀.d + τ * 0)) := by
      refine ⟨e - ω.a * y₀.c - ω.b * y₀.d - ω.c * (y₀.a + y₀.c) - ω.d * (y₀.b + y₀.d),
        -(ω.a + ω.c), fun τ => ?_⟩
      have k := hτ τ
      dsimp only
      have e1 : y₀.c + τ * 1 = y₀.c + τ := by grind
      have e2 : y₀.d + τ * 0 = y₀.d := by grind
      rw [e1, e2]
      grind
    rcases affine_iff_of hωR (fun h => one_ne h.1) hline with ⟨_, h⟩ | ⟨hωc, ⟨h, _⟩ | ⟨_, hy⟩⟩
    · exact absurd (by grind : (1 : Fin p) = 0) one_ne
    · exact absurd h one_ne
    · have hωd : ω.d ≠ 0 := fun h => hωR ⟨hωc, h⟩
      have hd_all : ∀ s t, (feistelRound (pl r u v s t)).d = mid p := fun s t => by
        rw [hyd, hy₀]; exact hy
      refine ⟨hd_all, ?_⟩
      -- ω.a = 0 from moving along c; then y.b, which is x.d, is constant
      have hωa : ω.a = 0 := by
        have k0 := hτ 0
        have k1 := hτ 1
        rw [hωc, hy] at k0 k1
        rw [gμ_mid_right] at k0 k1
        grind
      intro s t
      have k := Hω s t
      have k0 := Hω 0 0
      rw [dot_fr, hωa, hωc, hd_all, gμ_mid_right] at k k0
      have hb : (feistelRound (pl r u v s t)).b = (feistelRound (pl r u v 0 0)).b :=
        eqL hωd (by grind)
      rw [fr_b, fr_b] at hb
      rw [hb]
      simp only [pl]
      grind
  by_cases hηR : η.c = 0 ∧ η.d = 0
  · by_cases hζR : ζ.c = 0 ∧ ζ.d = 0
    · exfalso
      have ha := hzero η e₁ (fun s t => (H s t).1) hηR
      have hb := hzero ζ e₂ (fun s t => (H s t).2) hζR
      obtain ⟨c1, c2⟩ := hηζ ζ.b (-η.b) (by rw [ha, hb]; grind) (by grind)
        (by rw [hηR.1, hζR.1]; grind) (by rw [hηR.2, hζR.2]; grind)
      have := hηζ 1 0 (by rw [ha]; grind) (by grind) (by rw [hηR.1]; grind)
        (by rw [hηR.2]; grind)
      exact one_ne this.1
    · exact main ζ e₂ (fun s t => (H s t).2) hζR
  · exact main η e₁ (fun s t => (H s t).1) hηR

/-- The same for a plane containing (0, 1, 0, 0): then y.c = m throughout and the plane's own d
is constant. -/
theorem diag_second {r u v η ζ : St p} {e₁ e₂ θa θb E : Fin p} (hηζ : Indep η ζ)
    (hB : HasB u v) (hθ0 : ¬(θa = 0 ∧ θb = 0))
    (hK : ∀ s t, θa * (feistelRound (pl r u v s t)).c + θb * (feistelRound (pl r u v s t)).d = E)
    (H : ∀ s t, dot η (feistelRound (feistelRound (pl r u v s t))) = e₁ ∧
      dot ζ (feistelRound (feistelRound (pl r u v s t))) = e₂) :
    ∀ s t, (pl r u v s t).d = r.d := by
  obtain ⟨s₀, t₀, h1, h2, h3, h4⟩ := hB
  have hmove : ∀ s t τ, feistelRound (pl r u v (s + τ * s₀) (t + τ * t₀)) =
      ⟨(feistelRound (pl r u v s t)).a, (feistelRound (pl r u v s t)).b,
        (feistelRound (pl r u v s t)).c, (feistelRound (pl r u v s t)).d + τ⟩ := by
    intro s t τ
    rw [pl_shift, h1, h2, h3, h4]
    have e1 : (pl r u v s t).a + τ * 0 = (pl r u v s t).a := by grind
    have e3 : (pl r u v s t).c + τ * 0 = (pl r u v s t).c := by grind
    have e4 : (pl r u v s t).d + τ * 0 = (pl r u v s t).d := by grind
    rw [e1, e3, e4]
    simp only [feistelRound, St.mk.injEq]
    grind
  have hθb : θb = 0 := by
    have k0 := hK 0 0
    have k1 := hK (0 + 1 * s₀) (0 + 1 * t₀)
    rw [hmove] at k1
    dsimp only at k1
    grind
  have hθa : θa ≠ 0 := fun h => hθ0 ⟨h, hθb⟩
  have hyc : ∀ s t, (feistelRound (pl r u v s t)).c = (feistelRound (pl r u v 0 0)).c := by
    intro s t
    apply eqL hθa
    have k := hK s t
    have k0 := hK 0 0
    rw [hθb] at k k0
    grind
  have hzero : ∀ (φ : St p) (e : Fin p),
      (∀ s t, dot φ (feistelRound (feistelRound (pl r u v s t))) = e) →
      φ.c = 0 ∧ φ.d = 0 → φ.b = 0 := by
    intro φ e Hφ hR
    have k0 := Hφ 0 0
    have k1 := Hφ (0 + 1 * s₀) (0 + 1 * t₀)
    rw [hmove] at k1
    unfold dot at k0 k1
    simp only [fr_a, fr_b] at k0 k1
    rw [hR.1, hR.2] at k0 k1
    grind
  have main : ∀ (ω : St p) (e : Fin p),
      (∀ s t, dot ω (feistelRound (feistelRound (pl r u v s t))) = e) →
      ¬(ω.c = 0 ∧ ω.d = 0) → ∀ s t, (pl r u v s t).d = r.d := by
    intro ω e Hω hωR
    have hτ : ∀ τ, ω.a * (feistelRound (pl r u v 0 0)).c +
        ω.b * ((feistelRound (pl r u v 0 0)).d + τ) +
        ω.c * ((feistelRound (pl r u v 0 0)).a + (feistelRound (pl r u v 0 0)).c) +
        ω.d * ((feistelRound (pl r u v 0 0)).b + ((feistelRound (pl r u v 0 0)).d + τ)) +
        gμ ω.c ω.d (feistelRound (pl r u v 0 0)).c ((feistelRound (pl r u v 0 0)).d + τ) = e := by
      intro τ
      have k := Hω (0 + τ * s₀) (0 + τ * t₀)
      rw [hmove, dot_fr] at k
      exact k
    have hc0 := hyc
    generalize hy₀ : feistelRound (pl r u v 0 0) = y₀ at hτ hc0
    have hline : AffAlong (fun τ => gμ ω.c ω.d (y₀.c + τ * 0) (y₀.d + τ * 1)) := by
      refine ⟨e - ω.a * y₀.c - ω.b * y₀.d - ω.c * (y₀.a + y₀.c) - ω.d * (y₀.b + y₀.d),
        -(ω.b + ω.d), fun τ => ?_⟩
      have k := hτ τ
      dsimp only
      have e1 : y₀.c + τ * 0 = y₀.c := by grind
      have e2 : y₀.d + τ * 1 = y₀.d + τ := by grind
      rw [e1, e2]
      grind
    rcases affine_iff_of hωR (fun h => one_ne h.2) hline with ⟨_, h⟩ | ⟨hωc, ⟨_, hy⟩ | ⟨h, _⟩⟩
    · exact absurd (by grind : (1 : Fin p) = 0) one_ne
    · have hωd : ω.d ≠ 0 := fun h => hωR ⟨hωc, h⟩
      have hωbd : ω.b + ω.d = 0 := by
        have k0 := hτ 0
        have k1 := hτ 1
        rw [hωc, hy] at k0 k1
        rw [gμ_mid_left] at k0 k1
        grind
      intro s t
      have k := Hω s t
      have k0 := Hω 0 0
      rw [dot_fr, hωc] at k k0
      rw [hc0 s t, hy, gμ_mid_left] at k
      rw [hy₀, hy, gμ_mid_left] at k0
      have hb : (feistelRound (pl r u v s t)).b = y₀.b := by
        apply eqL hωd
        grind
      rw [fr_b, ← hy₀, fr_b] at hb
      rw [hb]
      simp only [pl]
      grind
    · exact absurd h one_ne
  by_cases hηR : η.c = 0 ∧ η.d = 0
  · by_cases hζR : ζ.c = 0 ∧ ζ.d = 0
    · exfalso
      have ha := hzero η e₁ (fun s t => (H s t).1) hηR
      have hb := hzero ζ e₂ (fun s t => (H s t).2) hζR
      obtain ⟨c1, c2⟩ := hηζ ζ.a (-η.a) (by grind) (by rw [ha, hb]; grind)
        (by rw [hηR.1, hζR.1]; grind) (by rw [hηR.2, hζR.2]; grind)
      have := hηζ 1 0 (by grind) (by rw [ha]; grind) (by rw [hηR.1]; grind)
        (by rw [hηR.2]; grind)
      exact one_ne this.1
    · exact main ζ e₂ (fun s t => (H s t).2) hζR
  · exact main η e₁ (fun s t => (H s t).1) hηR

/-- Two steps into a plane, for a plane whose right halves move along a line (u's right half
nonzero): the plane is {b = 0, d = m}. -/
theorem two_steps_line {r u v η ζ : St p} {e₁ e₂ θa θb E : Fin p} (huv : Indep u v)
    (hηζ : Indep η ζ) (hu : ¬(u.c = 0 ∧ u.d = 0)) (hD : u.c * v.d = u.d * v.c)
    (hθ0 : ¬(θa = 0 ∧ θb = 0))
    (hK : ∀ s t, θa * (feistelRound (pl r u v s t)).c + θb * (feistelRound (pl r u v s t)).d = E)
    (H : ∀ s t, dot η (feistelRound (feistelRound (pl r u v s t))) = e₁ ∧
      dot ζ (feistelRound (feistelRound (pl r u v s t))) = e₂) :
    r.b = 0 ∧ r.d = mid p ∧ u.b = 0 ∧ u.d = 0 ∧ v.b = 0 ∧ v.d = 0 := by
  -- one step already maps the plane into a plane
  have hfam := plane_one_step (r := r) (u := u) (v := v) (η := ⟨u.d, -u.c, 0, 0⟩)
    (ζ := ⟨0, 0, θa, θb⟩) (e₁ := u.d * r.c - u.c * r.d) (e₂ := E) huv
    (fun c₁ c₂ h1 h2 h3 h4 => by
      dsimp only at h1 h2 h3 h4
      have hc1 : c₁ = 0 := by
        apply Classical.byContradiction
        intro hc
        exact hu ⟨cancelL hc (by grind), cancelL hc (by grind)⟩
      refine ⟨hc1, ?_⟩
      apply Classical.byContradiction
      intro hc
      exact hθ0 ⟨cancelL hc (by grind), cancelL hc (by grind)⟩)
    (fun s t => by
      refine ⟨?_, ?_⟩
      · unfold dot; simp only [feistelRound, pl]; grind
      · unfold dot; dsimp only; rw [← hK s t]; grind)
  have hxd : (∀ s t, (pl r u v s t).d = r.d) → u.d = 0 ∧ v.d = 0 := by
    intro h
    have h1 := h 1 0
    have h2 := h 0 1
    simp only [pl] at h1 h2
    exact ⟨by grind, by grind⟩
  rcases hfam with h1 | ⟨w₁, w₂, hw1, hsq, huw, hvw, hB⟩ | ⟨hrc, huc, hvc, hA⟩ |
    ⟨hrd, hud, hvd, hA⟩
  · exact absurd ⟨h1.1, h1.2.1⟩ hu
  · exfalso
    obtain ⟨hud, -⟩ := hxd (diag_second hηζ hB hθ0 hK H)
    have hw2 : w₂ ≠ 0 := by
      intro h0
      rw [h0] at hsq
      exact hw1 ((domL (by grind : w₁ * w₁ = 0)).elim id id)
    rw [hud] at huw
    exact hu ⟨cancelL hw2 (by grind), hud⟩
  · exfalso
    obtain ⟨hud, -⟩ := hxd (axis_second hηζ hA hθ0 hK H).2
    exact hu ⟨huc, hud⟩
  · obtain ⟨hyd, -⟩ := axis_second hηζ hA hθ0 hK H
    -- y.d = x.b + F₂(x.c, m) = x.b + m, so x.b = 0 throughout
    have hb : ∀ s t, (pl r u v s t).b = 0 := by
      intro s t
      have k := hyd s t
      have hx : (pl r u v s t).d = mid p := by simp only [pl]; rw [hrd, hud, hvd]; grind
      simp only [feistelRound] at k
      rw [hx, fold_snd_mid] at k
      grind
    have b0 := hb 0 0
    have b1 := hb 1 0
    have b2 := hb 0 1
    simp only [pl] at b0 b1 b2
    exact ⟨by grind, hrd, by grind, hud, by grind, hvd⟩

/-- D' = 0. -/
theorem two_steps_degen {r u v η ζ : St p} {e₁ e₂ : Fin p} (huv : Indep u v) (hηζ : Indep η ζ)
    (hD' : η.c * ζ.d - η.d * ζ.c = 0)
    (H : ∀ s t, dot η (feistelRound (feistelRound (pl r u v s t))) = e₁ ∧
      dot ζ (feistelRound (feistelRound (pl r u v s t))) = e₂) :
    r.b = 0 ∧ r.d = mid p ∧ u.b = 0 ∧ u.d = 0 ∧ v.b = 0 ∧ v.d = 0 := by
  -- a combination θ of η, ζ with no right half
  obtain ⟨c₁, c₂, hc, hd, hne⟩ : ∃ c₁ c₂ : Fin p, c₁ * η.c + c₂ * ζ.c = 0 ∧
      c₁ * η.d + c₂ * ζ.d = 0 ∧ ¬(c₁ = 0 ∧ c₂ = 0) := by
    by_cases h1 : η.c = 0 ∧ η.d = 0
    · exact ⟨1, 0, by rw [h1.1]; grind, by rw [h1.2]; grind, fun h => one_ne h.1⟩
    · by_cases h2 : η.c = 0
      · have hηd : η.d ≠ 0 := fun h => h1 ⟨h2, h⟩
        have hζc : ζ.c = 0 := by rw [h2] at hD'; exact cancelL hηd (by grind)
        exact ⟨ζ.d, -η.d, by rw [h2, hζc]; grind, by grind, fun h => hηd (by grind)⟩
      · exact ⟨ζ.c, -η.c, by grind, by grind, fun h => h2 (by grind)⟩
  have hθ0 : ¬(c₁ * η.a + c₂ * ζ.a = 0 ∧ c₁ * η.b + c₂ * ζ.b = 0) := by
    rintro ⟨ha, hb⟩
    exact hne (hηζ c₁ c₂ ha hb hc hd)
  have hK : ∀ s t, (c₁ * η.a + c₂ * ζ.a) * (feistelRound (pl r u v s t)).c +
      (c₁ * η.b + c₂ * ζ.b) * (feistelRound (pl r u v s t)).d = c₁ * e₁ + c₂ * e₂ := by
    intro s t
    obtain ⟨h1, h2⟩ := H s t
    unfold dot at h1 h2
    simp only [fr_a, fr_b] at h1 h2
    generalize (feistelRound (feistelRound (pl r u v s t))).c = zc at h1 h2
    generalize (feistelRound (feistelRound (pl r u v s t))).d = zd at h1 h2
    rw [← h1, ← h2]
    have : (c₁ * η.c + c₂ * ζ.c) * zc + (c₁ * η.d + c₂ * ζ.d) * zd = 0 := by
      rw [hc, hd]; grind
    grind
  have hK' : ∀ s t, dot ⟨0, 0, c₁ * η.a + c₂ * ζ.a, c₁ * η.b + c₂ * ζ.b⟩
      (feistelRound (pl r u v s t)) = c₁ * e₁ + c₂ * e₂ := by
    intro s t; unfold dot; dsimp only; rw [← hK s t]; grind
  by_cases hD : u.c * v.d - u.d * v.c = 0
  · by_cases h0 : u.c = 0 ∧ u.d = 0 ∧ v.c = 0 ∧ v.d = 0
    · -- the right half is fixed: θ · y is θ.a x.a + θ.b x.b + const, constant on the plane
      exfalso
      have k0 := hK 0 0
      have k1 := hK 1 0
      have k2 := hK 0 1
      simp only [feistelRound, pl] at k0 k1 k2
      rw [h0.1, h0.2.1, h0.2.2.1, h0.2.2.2] at k0 k1 k2
      have hx : ∀ s t : Fin p, r.c + s * 0 + t * 0 = r.c ∧ r.d + s * 0 + t * 0 = r.d :=
        fun s t => ⟨by grind, by grind⟩
      rw [(hx 0 0).1, (hx 0 0).2] at k0
      rw [(hx 1 0).1, (hx 1 0).2] at k1
      rw [(hx 0 1).1, (hx 0 1).2] at k2
      exact hθ0 (huv.left h0 (by grind) (by grind))
    · by_cases hu : u.c = 0 ∧ u.d = 0
      · have hv : ¬(v.c = 0 ∧ v.d = 0) := fun hv => h0 ⟨hu.1, hu.2, hv.1, hv.2⟩
        have := two_steps_line (r := r) (u := v) (v := u) huv.swap hηζ hv (by grind) hθ0
          (fun s t => by rw [pl_swap]; exact hK t s) (fun s t => by rw [pl_swap]; exact H t s)
        obtain ⟨h1, h2, h3, h4, h5, h6⟩ := this
        exact ⟨h1, h2, h5, h6, h3, h4⟩
      · exact two_steps_line huv hηζ hu (by grind) hθ0 hK H
  · exfalso
    obtain ⟨-, -, h3, h4⟩ := plane_full hD hK'
    exact hθ0 ⟨h3, h4⟩

/-- D' ≠ 0 and the plane contains a direction with no right half. -/
theorem two_steps_ldir {r u v η ζ : St p} {e₁ e₂ s₀ t₀ : Fin p}
    (hD' : η.c * ζ.d - η.d * ζ.c ≠ 0)
    (hR : s₀ * u.c + t₀ * v.c = 0 ∧ s₀ * u.d + t₀ * v.d = 0)
    (hL : ¬(s₀ * u.a + t₀ * v.a = 0 ∧ s₀ * u.b + t₀ * v.b = 0))
    (H : ∀ s t, dot η (feistelRound (feistelRound (pl r u v s t))) = e₁ ∧
      dot ζ (feistelRound (feistelRound (pl r u v s t))) = e₂) : False := by
  have hy : ∀ τ, feistelRound (pl r u v (0 + τ * s₀) (0 + τ * t₀)) =
      ⟨r.c, r.d, r.a + (bsFold r.c r.d).1 + τ * (s₀ * u.a + t₀ * v.a),
        r.b + (bsFold r.c r.d).2 + τ * (s₀ * u.b + t₀ * v.b)⟩ := by
    intro τ
    rw [pl_shift, hR.1, hR.2]
    simp only [pl, feistelRound, St.mk.injEq]
    have e1 : r.c + 0 * u.c + 0 * v.c + τ * 0 = r.c := by grind
    have e2 : r.d + 0 * u.d + 0 * v.d + τ * 0 = r.d := by grind
    rw [e1, e2]
    refine ⟨rfl, rfl, by grind, by grind⟩
  generalize hA : s₀ * u.a + t₀ * v.a = ea at hy hL
  generalize hB : s₀ * u.b + t₀ * v.b = eb at hy hL
  generalize r.a + (bsFold r.c r.d).1 = Y₁ at hy
  generalize r.b + (bsFold r.c r.d).2 = Y₂ at hy
  -- along τ, both μ · G for η and ζ are affine; Cramer separates G₁ and G₂
  have hη : ∀ τ, η.c * gμ 1 0 (Y₁ + τ * ea) (Y₂ + τ * eb) + η.d * gμ 0 1 (Y₁ + τ * ea) (Y₂ + τ * eb) =
      e₁ - (η.a * (Y₁ + τ * ea) + η.b * (Y₂ + τ * eb) + η.c * (r.c + (Y₁ + τ * ea)) +
        η.d * (r.d + (Y₂ + τ * eb))) := by
    intro τ
    have k := (H (0 + τ * s₀) (0 + τ * t₀)).1
    rw [hy, dot_fr, gμ_lin] at k
    dsimp only at k
    grind
  have hζ : ∀ τ, ζ.c * gμ 1 0 (Y₁ + τ * ea) (Y₂ + τ * eb) + ζ.d * gμ 0 1 (Y₁ + τ * ea) (Y₂ + τ * eb) =
      e₂ - (ζ.a * (Y₁ + τ * ea) + ζ.b * (Y₂ + τ * eb) + ζ.c * (r.c + (Y₁ + τ * ea)) +
        ζ.d * (r.d + (Y₂ + τ * eb))) := by
    intro τ
    have k := (H (0 + τ * s₀) (0 + τ * t₀)).2
    rw [hy, dot_fr, gμ_lin] at k
    dsimp only at k
    grind
  apply G_not_affine (x₀ := Y₁) (y₀ := Y₂) hL
  · apply AffAlong.of_mul hD'
    refine ⟨ζ.d * (e₁ - (η.a * Y₁ + η.b * Y₂ + η.c * (r.c + Y₁) + η.d * (r.d + Y₂))) -
        η.d * (e₂ - (ζ.a * Y₁ + ζ.b * Y₂ + ζ.c * (r.c + Y₁) + ζ.d * (r.d + Y₂))),
      -(ζ.d * (η.a * ea + η.b * eb + η.c * ea + η.d * eb)) +
        η.d * (ζ.a * ea + ζ.b * eb + ζ.c * ea + ζ.d * eb), fun τ => ?_⟩
    dsimp only
    rw [(cramer (hη τ) (hζ τ)).1]
    grind
  · apply AffAlong.of_mul hD'
    refine ⟨η.c * (e₂ - (ζ.a * Y₁ + ζ.b * Y₂ + ζ.c * (r.c + Y₁) + ζ.d * (r.d + Y₂))) -
        ζ.c * (e₁ - (η.a * Y₁ + η.b * Y₂ + η.c * (r.c + Y₁) + η.d * (r.d + Y₂))),
      -(η.c * (ζ.a * ea + ζ.b * eb + ζ.c * ea + ζ.d * eb)) +
        ζ.c * (η.a * ea + η.b * eb + η.c * ea + η.d * eb), fun τ => ?_⟩
    dsimp only
    rw [(cramer (hη τ) (hζ τ)).2]
    grind

/-- The quartic step: a square of a monic quadratic is not a quadratic. -/
theorem quartic_contra {D A0 A1 B0 B1 m α0 α1 α2 : Fin p}
    (h : ∀ q : Fin p, D * (q + (A0 + A1 * q + ((q - m) * (q - m) + q) - m) *
      (A0 + A1 * q + ((q - m) * (q - m) + q) - m) - (B0 + B1 * q) * (B0 + B1 * q) +
      (A0 + A1 * q + ((q - m) * (q - m) + q))) =
      α0 + α1 * (A0 + A1 * q + ((q - m) * (q - m) + q)) + α2 * (B0 + B1 * q + m)) : D = 0 := by
  -- P(q) = q² + k₁ q + k₀ with k₁ = A1 + 1 - 2m, k₀ = A0 + m² - m
  have hq := quartic_zero
    (c₀ := D * (A0 + m * m - m) * (A0 + m * m - m) + (D - α1) * (A0 + m * m - m) + D * m -
      D * B0 * B0 - α0 - α1 * m - α2 * (B0 + m))
    (c₁ := 2 * D * (A0 + m * m - m) * (A1 + 1 - 2 * m) + (D - α1) * (A1 + 1 - 2 * m) + D -
      2 * D * B0 * B1 - α2 * B1)
    (c₂ := D * ((A1 + 1 - 2 * m) * (A1 + 1 - 2 * m) + 2 * (A0 + m * m - m)) + (D - α1) -
      D * B1 * B1)
    (c₃ := 2 * D * (A1 + 1 - 2 * m)) (c₄ := D) (fun q => by have := h q; grind)
  exact hq.2.2.2.2

/-- D' ≠ 0 and the plane's right halves cover 𝔽ₚ². -/
theorem two_steps_full {r u v η ζ : St p} {e₁ e₂ : Fin p}
    (hD : u.c * v.d - u.d * v.c ≠ 0) (hD' : η.c * ζ.d - η.d * ζ.c ≠ 0)
    (H : ∀ s t, dot η (feistelRound (feistelRound (pl r u v s t))) = e₁ ∧
      dot ζ (feistelRound (feistelRound (pl r u v s t))) = e₂) : False := by
  obtain ⟨δ, hδ⟩ := solve hD 1
  -- the point of the plane above the right half (q, m)
  have hx : ∀ q, pl r u v (δ * (v.d * (q - r.c) - v.c * (mid p - r.d)))
      (δ * (u.c * (mid p - r.d) - u.d * (q - r.c))) =
      ⟨(r.a + δ * (u.a * (v.c * r.d - v.d * r.c - v.c * mid p) + v.a * (u.d * r.c + u.c * mid p -
          u.c * r.d))) + δ * (u.a * v.d - v.a * u.d) * q,
        (r.b + δ * (u.b * (v.c * r.d - v.d * r.c - v.c * mid p) + v.b * (u.d * r.c + u.c * mid p -
          u.c * r.d))) + δ * (u.b * v.d - v.b * u.d) * q, q, mid p⟩ := by
    intro q
    simp only [pl, St.mk.injEq]
    refine ⟨by grind, by grind, ?_, ?_⟩
    · calc r.c + δ * (v.d * (q - r.c) - v.c * (mid p - r.d)) * u.c +
            δ * (u.c * (mid p - r.d) - u.d * (q - r.c)) * v.c
          = r.c + ((u.c * v.d - u.d * v.c) * δ) * (q - r.c) := by grind
        _ = q := by rw [hδ]; grind
    · calc r.d + δ * (v.d * (q - r.c) - v.c * (mid p - r.d)) * u.d +
            δ * (u.c * (mid p - r.d) - u.d * (q - r.c)) * v.d
          = r.d + ((u.c * v.d - u.d * v.c) * δ) * (mid p - r.d) := by grind
        _ = mid p := by rw [hδ]; grind
  generalize r.a + δ * (u.a * (v.c * r.d - v.d * r.c - v.c * mid p) + v.a * (u.d * r.c +
    u.c * mid p - u.c * r.d)) = A0 at hx
  generalize δ * (u.a * v.d - v.a * u.d) = A1 at hx
  generalize r.b + δ * (u.b * (v.c * r.d - v.d * r.c - v.c * mid p) + v.b * (u.d * r.c +
    u.c * mid p - u.c * r.d)) = B0 at hx
  generalize δ * (u.b * v.d - v.b * u.d) = B1 at hx
  apply hD'
  apply quartic_contra (A0 := A0) (A1 := A1) (B0 := B0) (B1 := B1) (m := mid p)
    (α0 := ζ.d * e₁ - η.d * e₂) (α1 := η.d * ζ.a - ζ.d * η.a) (α2 := η.d * ζ.b - ζ.d * η.b)
  intro q
  obtain ⟨h1, h2⟩ := H _ _
  rw [hx] at h1 h2
  unfold dot at h1 h2
  simp only [feistelRound] at h1 h2
  rw [fold_snd_mid] at h1 h2
  have hf : (bsFold q (mid p)).1 = (q - mid p) * (q - mid p) + q := by
    rw [bsFold_fst, ctr_def, ctr_mid]; grind
  rw [hf] at h1 h2
  generalize (bsFold (A0 + A1 * q + ((q - mid p) * (q - mid p) + q)) (B0 + B1 * q + mid p)).2 = w
    at h1 h2
  rw [bsFold_fst, ctr_def, ctr_def] at h1 h2
  have hm : B0 + B1 * q + mid p - mid p = B0 + B1 * q := by grind
  rw [hm] at h1 h2
  clear H hx hδ hD hf hm
  generalize A0 + A1 * q + ((q - mid p) * (q - mid p) + q) = Yc at h1 h2 ⊢
  generalize B0 + B1 * q = Yb at h1 h2 ⊢
  generalize mid p = m at h1 h2 ⊢
  generalize hP : q + ((Yc - m) * (Yc - m) - Yb * Yb + Yc) = P at h1 h2
  have hP' : q + (Yc - m) * (Yc - m) - Yb * Yb + Yc = P := by rw [← hP]; grind
  rw [hP', ← h1, ← h2]
  grind

/-- **Theorem J3 (only one plane survives two steps).**  If two Feistel steps map the plane
r + s u + t v (u, v independent) into a plane, then it is the plane {b = 0, d = m}. -/
theorem two_steps_unique {r u v η ζ : St p} {e₁ e₂ : Fin p} (huv : Indep u v) (hηζ : Indep η ζ)
    (H : ∀ s t, dot η (feistelRound (feistelRound (pl r u v s t))) = e₁ ∧
      dot ζ (feistelRound (feistelRound (pl r u v s t))) = e₂) :
    r.b = 0 ∧ r.d = mid p ∧ u.b = 0 ∧ u.d = 0 ∧ v.b = 0 ∧ v.d = 0 := by
  by_cases hD' : η.c * ζ.d - η.d * ζ.c = 0
  · exact two_steps_degen huv hηζ hD' H
  exfalso
  by_cases hD : u.c * v.d - u.d * v.c = 0
  · -- a direction with no right half
    by_cases hu : u.c = 0 ∧ u.d = 0
    · apply two_steps_ldir (s₀ := 1) (t₀ := 0) hD' ⟨by rw [hu.1]; grind, by rw [hu.2]; grind⟩
        (fun h => ?_) H
      have := huv 1 0 (by grind) (by grind) (by rw [hu.1]; grind) (by rw [hu.2]; grind)
      exact one_ne this.1
    · obtain ⟨l, hlc, hld⟩ := par_of_det (v := v) hu (by grind)
      apply two_steps_ldir (s₀ := -l) (t₀ := 1) hD' ⟨by rw [hlc]; grind, by rw [hld]; grind⟩
        (fun h => ?_) H
      have := huv l (-1) (by grind) (by grind) (by rw [hlc]; grind) (by rw [hld]; grind)
      exact neg_one_ne this.2
  · exact two_steps_full hD hD' H

end MonsterHash.Shape
