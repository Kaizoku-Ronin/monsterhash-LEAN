/-
Theorem J, part 4: the exact one- and two-step shape, at every modulus.

One Feistel step maps an affine subspace into one of the same dimension exactly for
* lines whose direction has no right half (`line_one_step`, `line_one_step_of`);
* planes in the four families of `OneStep` (`plane_one_step_iff`);
* hyperplanes whose functional has no left half (`hyperplane_one_step`,
  `hyperplane_one_step_of`).
Two steps keep exactly one plane, {b = 0, d = m} (`two_steps_plane_iff`), no line
(`two_steps_no_line`) and no hyperplane (`two_steps_no_hyperplane`).

Counting the families gives (p + 1)p³ lines, 2p³ + 3p² planes and (p + 1)p hyperplanes for one
step: the numbers the exhaustive search found at p = 7 and p = 31.
-/
import MonsterHash.ShapeTwo

namespace MonsterHash.Shape
open MonsterHash MonsterHash.Fold MonsterHash.Round

variable {p : Nat} [NeZero p] [Modulus p]

/-! ## Helpers -/

/-- An injective map of 𝔽ₚ is onto (pigeonhole). -/
theorem onto_of_inj {f : Fin p → Fin p} (hf : ∀ a b, f a = f b → a = b) (x : Fin p) :
    ∃ t, f t = x := by
  apply Classical.byContradiction
  intro hno
  let M := (List.finRange p).map f
  have hMnd : M.Nodup := by
    rw [List.nodup_iff_pairwise_ne]
    apply List.Pairwise.map _ _ ((List.nodup_iff_pairwise_ne).1 (List.nodup_finRange p))
    intro u v huv hau
    exact huv (hf u v hau)
  have nd : (x :: M).Nodup := List.nodup_cons.2 ⟨fun hx => hno (by
      obtain ⟨t, -, ht⟩ := List.mem_map.1 hx
      exact ⟨t, ht⟩), hMnd⟩
  have := nd.length_le_of_subset (l₂ := List.finRange p) (fun z _ => List.mem_finRange z)
  simp only [M, List.length_cons, List.length_map, List.length_finRange] at this
  omega

/-- A Feistel step is injective. -/
theorem fr_inj {x y : St p} (h : feistelRound x = feistelRound y) : x = y := by
  obtain ⟨xa, xb, xc, xd⟩ := x
  obtain ⟨ya, yb, yc, yd⟩ := y
  simp only [feistelRound, St.mk.injEq] at h ⊢
  obtain ⟨h1, h2, h3, h4⟩ := h
  subst h1 h2
  exact ⟨by grind, by grind, rfl, rfl⟩

theorem solve2 {a b : Fin p} (h : ¬(a = 0 ∧ b = 0)) (x : Fin p) :
    ∃ s t : Fin p, a * s + b * t = x := by
  by_cases ha : a = 0
  · have hb : b ≠ 0 := fun hb => h ⟨ha, hb⟩
    obtain ⟨t, ht⟩ := solve hb x
    exact ⟨0, t, by rw [ha]; grind⟩
  · obtain ⟨s, hs⟩ := solve ha x
    exact ⟨s, 0, by grind⟩

/-- A 2 × 2 system with zero determinant has a nonzero solution. -/
theorem ker2 {p1 p2 q1 q2 : Fin p} (h : p1 * q2 = p2 * q1) :
    ∃ α β : Fin p, ¬(α = 0 ∧ β = 0) ∧ α * p1 + β * p2 = 0 ∧ α * q1 + β * q2 = 0 := by
  by_cases hp : p1 = 0 ∧ p2 = 0
  · by_cases hq : q1 = 0 ∧ q2 = 0
    · exact ⟨1, 0, fun hz => one_ne hz.1, by rw [hp.1, hp.2]; grind, by rw [hq.1, hq.2]; grind⟩
    · exact ⟨q2, -q1, fun hz => hq ⟨by grind, hz.1⟩, by rw [hp.1, hp.2]; grind, by grind⟩
  · exact ⟨p2, -p1, fun hz => hp ⟨by grind, hz.1⟩, by grind, by grind⟩

/-- Two vectors orthogonal to the same nonzero vector are parallel. -/
theorem perp_par {s₀ t₀ x1 x2 y1 y2 : Fin p} (h0 : ¬(s₀ = 0 ∧ t₀ = 0))
    (hx : s₀ * x1 + t₀ * x2 = 0) (hy : s₀ * y1 + t₀ * y2 = 0) : x1 * y2 = x2 * y1 := by
  have e1 : s₀ * (x1 * y2 - x2 * y1) = 0 := by
    calc s₀ * (x1 * y2 - x2 * y1) = y2 * (s₀ * x1 + t₀ * x2) - x2 * (s₀ * y1 + t₀ * y2) := by
          grind
      _ = 0 := by rw [hx, hy]; grind
  have e2 : t₀ * (x1 * y2 - x2 * y1) = 0 := by
    calc t₀ * (x1 * y2 - x2 * y1) = x1 * (s₀ * y1 + t₀ * y2) - y1 * (s₀ * x1 + t₀ * x2) := by
          grind
      _ = 0 := by rw [hx, hy]; grind
  by_cases hs : s₀ = 0
  · have ht : t₀ ≠ 0 := fun ht => h0 ⟨hs, ht⟩
    have := cancelL ht e2
    grind
  · have := cancelL hs e1
    grind

theorem fold_snd_mid_left (y : Fin p) : (bsFold (mid p) y).2 = y := by
  rw [bsFold_snd, ctr_mid]; grind

theorem gμ_zero (x y : Fin p) : gμ 0 0 x y = 0 := by unfold gμ; grind

/-- A quadratic with nonzero leading coefficient is not injective on 𝔽ₚ. -/
theorem quad_not_inj {A B C : Fin p} {f : Fin p → Fin p} (hC : C ≠ 0)
    (hf : ∀ t₁ t₂, f t₁ = f t₂ → t₁ = t₂) (h : ∀ t, f t = A + t * B + t * t * C) : False := by
  have hcol : ∀ t₁ t₂, t₁ ≠ t₂ → (t₁ - t₂) * (B + (t₁ + t₂) * C) = 0 → False := by
    intro t₁ t₂ hne h0
    apply hne
    apply hf
    rw [h t₁, h t₂]
    have e : A + t₁ * B + t₁ * t₁ * C - (A + t₂ * B + t₂ * t₂ * C) =
        (t₁ - t₂) * (B + (t₁ + t₂) * C) := by grind
    rw [h0] at e
    grind
  have h2 : (1 : Fin p) ≠ -1 := by
    intro h1
    apply two_ne (p := p)
    calc (2 : Fin p) = 1 - -1 := by grind
      _ = 0 := by rw [← h1]; grind
  obtain ⟨T, hT⟩ := solve hC (-B)
  by_cases hT0 : T = 0
  · rw [hT0] at hT
    exact hcol 1 (-1) h2 (by grind)
  · exact hcol T 0 hT0 (by grind)

/-! ## Theorem J2, converse: the four families survive one step -/

/-- **Theorem J2 (⇐).**  One step maps every plane of the four families into a plane. -/
theorem plane_one_step_of {r u v : St p} (h : OneStep r u v) :
    ∃ η ζ : St p, ∃ e₁ e₂ : Fin p, Indep η ζ ∧ ∀ s t,
      dot η (feistelRound (pl r u v s t)) = e₁ ∧ dot ζ (feistelRound (pl r u v s t)) = e₂ := by
  rcases h with ⟨huc, hud, hvc, hvd⟩ | ⟨w₁, w₂, hw1, hsq, huw, hvw, s₀, t₀, hB1, hB2, hB3, hB4⟩ |
    ⟨hrc, huc, hvc, s₀, t₀, hA1, hA2, hA3, hA4⟩ | ⟨hrd, hud, hvd, s₀, t₀, hA1, hA2, hA3, hA4⟩
  · -- family 1: the right half is fixed, so the image's left half is fixed
    refine ⟨⟨1, 0, 0, 0⟩, ⟨0, 1, 0, 0⟩, r.c, r.d, fun c₁ c₂ h1 h2 _ _ => ?_,
      fun s t => ⟨?_, ?_⟩⟩
    · dsimp only at h1 h2; exact ⟨by grind, by grind⟩
    · unfold dot; simp only [feistelRound, pl, huc, hvc]; grind
    · unfold dot; simp only [feistelRound, pl, hud, hvd]; grind
  · -- family 2: the right half moves along a diagonal and the plane contains (0, 1, 0, 0)
    have h0 : ¬(s₀ = 0 ∧ t₀ = 0) := fun hz => one_ne (by rw [← hB2, hz.1, hz.2]; grind)
    obtain ⟨δ, hδ⟩ := solve hw1 1
    have hud : u.d = u.c * (w₂ * δ) := by
      calc u.d = (w₁ * δ) * u.d := by rw [hδ]; grind
        _ = (u.d * w₁) * δ := by grind
        _ = (u.c * w₂) * δ := by rw [huw]
        _ = u.c * (w₂ * δ) := by grind
    have hvd : v.d = v.c * (w₂ * δ) := by
      calc v.d = (w₁ * δ) * v.d := by rw [hδ]; grind
        _ = (v.d * w₁) * δ := by grind
        _ = (v.c * w₂) * δ := by rw [hvw]
        _ = v.c * (w₂ * δ) := by grind
    have hρ : w₂ * δ * (w₂ * δ) = 1 := by
      calc w₂ * δ * (w₂ * δ) = (w₂ * w₂) * (δ * δ) := by grind
        _ = (w₁ * w₁) * (δ * δ) := by rw [hsq]
        _ = (w₁ * δ) * (w₁ * δ) := by grind
        _ = 1 := by rw [hδ]; grind
    obtain ⟨α, β, hαβ, k1, k2⟩ := ker2 (p1 := u.c) (p2 := u.a) (q1 := v.c) (q2 := v.a)
      (by have := perp_par h0 hB3 hB1; grind)
    generalize w₂ * δ = ρ at hud hvd hρ
    refine ⟨⟨w₂, -w₁, 0, 0⟩, ⟨α - β * (1 + 2 * (r.c - mid p) - 2 * (r.d - mid p) * ρ), 0, β, 0⟩,
      w₂ * r.c - w₁ * r.d,
      (α - β * (1 + 2 * (r.c - mid p) - 2 * (r.d - mid p) * ρ)) * r.c +
        β * (r.a + (bsFold r.c r.d).1), fun c₁ c₂ h1 h2 h3 _ => ?_, fun s t => ⟨?_, ?_⟩⟩
    · dsimp only at h1 h2 h3
      have hc1 : c₁ = 0 := cancelL hw1 (by grind)
      refine ⟨hc1, Classical.byContradiction fun hc2 => ?_⟩
      have hβ : β = 0 := cancelL hc2 (by grind)
      exact hαβ ⟨cancelL hc2 (by rw [hc1, hβ] at h1; grind), hβ⟩
    · have e : w₂ * (s * u.c + t * v.c) - w₁ * (s * u.d + t * v.d) = 0 := by
        calc _ = s * (u.c * w₂ - u.d * w₁) + t * (v.c * w₂ - v.d * w₁) := by grind
          _ = 0 := by rw [huw, hvw]; grind
      unfold dot; simp only [feistelRound, pl]; grind
    · unfold dot; simp only [feistelRound, pl]
      rw [bsFold_fst, bsFold_fst, hud, hvd]
      simp only [ctr_def]
      have e1 : β * (s * u.a + t * v.a) = -(α * (s * u.c + t * v.c)) := by
        calc β * (s * u.a + t * v.a) = s * (α * u.c + β * u.a) + t * (α * v.c + β * v.a) -
              α * (s * u.c + t * v.c) := by grind
          _ = -(α * (s * u.c + t * v.c)) := by rw [k1, k2]; grind
      have e2 : β * ((s * (u.c * ρ) + t * (v.c * ρ)) * (s * (u.c * ρ) + t * (v.c * ρ))) =
          β * ((s * u.c + t * v.c) * (s * u.c + t * v.c)) := by
        calc _ = β * ((s * u.c + t * v.c) * (s * u.c + t * v.c)) * (ρ * ρ) := by grind
          _ = _ := by rw [hρ]; grind
      grind
  · -- family 3: c is fixed at the centre and the plane contains (1, 0, 0, 0)
    have h0 : ¬(s₀ = 0 ∧ t₀ = 0) := fun hz => one_ne (by rw [← hA1, hz.1, hz.2]; grind)
    obtain ⟨α, β, hαβ, k1, k2⟩ := ker2 (p1 := u.d) (p2 := u.b + u.d) (q1 := v.d)
      (q2 := v.b + v.d) (by have := perp_par h0 hA4 hA2; grind)
    refine ⟨⟨1, 0, 0, 0⟩, ⟨0, α, 0, β⟩, r.c, α * r.d + β * (r.b + r.d),
      fun c₁ c₂ h1 h2 _ h4 => ?_, fun s t => ⟨?_, ?_⟩⟩
    · dsimp only at h1 h2 h4
      have hc1 : c₁ = 0 := by grind
      refine ⟨hc1, Classical.byContradiction fun hc2 => ?_⟩
      exact hαβ ⟨cancelL hc2 (by grind), cancelL hc2 (by grind)⟩
    · unfold dot; simp only [feistelRound, pl, huc, hvc]; grind
    · have hx : r.c + s * u.c + t * v.c = mid p := by rw [huc, hvc, hrc]; grind
      unfold dot; simp only [feistelRound, pl]
      rw [hx, fold_snd_mid_left]
      have e : α * (s * u.d + t * v.d) + β * (s * u.b + t * v.b + (s * u.d + t * v.d)) = 0 := by
        calc _ = s * (α * u.d + β * (u.b + u.d)) + t * (α * v.d + β * (v.b + v.d)) := by grind
          _ = 0 := by rw [k1, k2]; grind
      grind
  · -- family 4: d is fixed at the centre and the plane contains (1, 0, 0, 0)
    have h0 : ¬(s₀ = 0 ∧ t₀ = 0) := fun hz => one_ne (by rw [← hA1, hz.1, hz.2]; grind)
    obtain ⟨α, β, hαβ, k1, k2⟩ := ker2 (p1 := u.c) (p2 := u.b) (q1 := v.c) (q2 := v.b)
      (by have := perp_par h0 hA3 hA2; grind)
    refine ⟨⟨0, 1, 0, 0⟩, ⟨α, 0, 0, β⟩, r.d, α * r.c + β * (r.b + mid p),
      fun c₁ c₂ h1 h2 _ h4 => ?_, fun s t => ⟨?_, ?_⟩⟩
    · dsimp only at h1 h2 h4
      have hc1 : c₁ = 0 := by grind
      refine ⟨hc1, Classical.byContradiction fun hc2 => ?_⟩
      exact hαβ ⟨cancelL hc2 (by grind), cancelL hc2 (by grind)⟩
    · unfold dot; simp only [feistelRound, pl, hud, hvd]; grind
    · have hx : r.d + s * u.d + t * v.d = mid p := by rw [hud, hvd, hrd]; grind
      unfold dot; simp only [feistelRound, pl]
      rw [hx, fold_snd_mid]
      have e : α * (s * u.c + t * v.c) + β * (s * u.b + t * v.b) = 0 := by
        calc _ = s * (α * u.c + β * u.b) + t * (α * v.c + β * v.b) := by grind
          _ = 0 := by rw [k1, k2]; grind
      grind

/-- **Theorem J2.**  One step maps the plane r + s u + t v (u, v independent) into a plane
exactly when it lies in one of the four families. -/
theorem plane_one_step_iff {r u v : St p} (huv : Indep u v) :
    (∃ η ζ : St p, ∃ e₁ e₂ : Fin p, Indep η ζ ∧ ∀ s t,
      dot η (feistelRound (pl r u v s t)) = e₁ ∧ dot ζ (feistelRound (pl r u v s t)) = e₂) ↔
    OneStep r u v :=
  ⟨fun ⟨_, _, _, _, hηζ, H⟩ => plane_one_step huv hηζ H, plane_one_step_of⟩

/-- **Theorem J3.**  Two steps map the plane r + s u + t v (u, v independent) into a plane
exactly when it is the plane {b = 0, d = m}. -/
theorem two_steps_plane_iff {r u v : St p} (huv : Indep u v) :
    (∃ η ζ : St p, ∃ e₁ e₂ : Fin p, Indep η ζ ∧ ∀ s t,
      dot η (feistelRound (feistelRound (pl r u v s t))) = e₁ ∧
      dot ζ (feistelRound (feistelRound (pl r u v s t))) = e₂) ↔
    (r.b = 0 ∧ r.d = mid p ∧ u.b = 0 ∧ u.d = 0 ∧ v.b = 0 ∧ v.d = 0) := by
  constructor
  · rintro ⟨η, ζ, e₁, e₂, hηζ, H⟩
    exact two_steps_unique huv hηζ H
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    refine ⟨⟨0, 1, 0, 0⟩, ⟨0, 0, 0, 1⟩, mid p, -1, fun c₁ c₂ _ k2 _ k4 => ?_, fun s t => ?_⟩
    · dsimp only at k2 k4; exact ⟨by grind, by grind⟩
    · have hx : pl r u v s t = ⟨r.a + s * u.a + t * v.a, 0, r.c + s * u.c + t * v.c, mid p⟩ := by
        unfold pl; rw [h1, h2, h3, h4, h5, h6]; congr 1 <;> grind
      obtain ⟨hb, hd⟩ := two_steps_plane (r.a + s * u.a + t * v.a) (r.c + s * u.c + t * v.c)
      rw [hx]
      unfold dot
      dsimp only
      constructor <;> grind

/-! ## No line survives two steps -/

/-- **Theorem J4 (lines).**  Two steps map no line into a line. -/
theorem two_steps_no_line {r u s w : St p} (hu : NZ u)
    (H : ∀ t, ∃ τ, feistelRound (feistelRound (ln r u t)) = ln s w τ) : False := by
  by_cases hR : u.c = 0 ∧ u.d = 0
  · -- one step maps the line onto a line whose direction has a nonzero right half
    have := line_one_step (r := feistelRound r) (u := ⟨0, 0, u.a, u.b⟩) (s := s) (w := w)
      (fun t => by rw [← line_one_step_of r u hR.1 hR.2 t]; exact H t)
    exact hu ⟨this.1, this.2, hR.1, hR.2⟩
  obtain ⟨τ, hτ⟩ : ∃ τ : Fin p → Fin p,
      ∀ t, feistelRound (feistelRound (ln r u t)) = ln s w (τ t) :=
    ⟨fun t => Classical.choose (H t), fun t => Classical.choose_spec (H t)⟩
  -- τ is injective, hence onto
  have hinj : ∀ t₁ t₂, τ t₁ = τ t₂ → t₁ = t₂ := by
    intro t₁ t₂ h
    have e : feistelRound (feistelRound (ln r u t₁)) =
        feistelRound (feistelRound (ln r u t₂)) := by rw [hτ t₁, hτ t₂, h]
    have e' := fr_inj (fr_inj e)
    simp only [ln, St.mk.injEq] at e'
    obtain ⟨-, -, e3, e4⟩ := e'
    have d3 : (t₁ - t₂) * u.c = 0 := by grind
    have d4 : (t₁ - t₂) * u.d = 0 := by grind
    rcases domL d3 with h3 | h3
    · grind
    · rcases domL d4 with h4 | h4
      · grind
      · exact absurd ⟨h3, h4⟩ hR
  have honto := onto_of_inj hinj
  have hab : ∀ t, r.a + t * u.a + (bsFold (r.c + t * u.c) (r.d + t * u.d)).1 = s.a + τ t * w.a ∧
      r.b + t * u.b + (bsFold (r.c + t * u.c) (r.d + t * u.d)).2 = s.b + τ t * w.b := by
    intro t
    have e := hτ t
    simp only [feistelRound, ln, St.mk.injEq] at e
    exact ⟨e.1, e.2.1⟩
  have hcd : ∀ t,
      r.c + t * u.c + (bsFold (s.a + τ t * w.a) (s.b + τ t * w.b)).1 = s.c + τ t * w.c ∧
      r.d + t * u.d + (bsFold (s.a + τ t * w.a) (s.b + τ t * w.b)).2 = s.d + τ t * w.d := by
    intro t
    have e := hτ t
    simp only [feistelRound, ln, St.mk.injEq] at e
    obtain ⟨e1, e2, e3, e4⟩ := e
    rw [e1, e2] at e3 e4
    exact ⟨e3, e4⟩
  by_cases hwL : w.a = 0 ∧ w.b = 0
  · -- the image's left half is a point, so G would be affine along the line
    apply G_not_affine (x₀ := r.c) (y₀ := r.d) hR
    · refine ⟨s.a - r.a - r.c, -(u.a + u.c), fun t => ?_⟩
      have e := (hab t).1
      rw [hwL.1] at e
      dsimp only
      unfold gμ
      grind
    · refine ⟨s.b - r.b - r.d, -(u.b + u.d), fun t => ?_⟩
      have e := (hab t).2
      rw [hwL.2] at e
      dsimp only
      unfold gμ
      grind
  -- the image's left half moves along a line: Theorem J1 along the original line
  have hκ : AffAlong (fun t => gμ w.b (-w.a) (r.c + t * u.c) (r.d + t * u.d)) := by
    refine ⟨w.b * s.a - w.a * s.b - w.b * (r.a + r.c) + w.a * (r.b + r.d),
      -(w.b * (u.a + u.c)) + w.a * (u.b + u.d), fun t => ?_⟩
    obtain ⟨e1, e2⟩ := hab t
    dsimp only
    unfold gμ
    grind
  -- the middle state's left half moves along a line: Theorem J1 along the image's left half
  have hν : AffAlong (fun σ => gμ u.d (-u.c) (s.a + σ * w.a) (s.b + σ * w.b)) := by
    refine ⟨u.d * (s.c - r.c - s.a) - u.c * (s.d - r.d - s.b),
      u.d * (w.c - w.a) - u.c * (w.d - w.b), fun σ => ?_⟩
    obtain ⟨t, ht⟩ := honto σ
    obtain ⟨e3, e4⟩ := hcd t
    rw [ht] at e3 e4
    dsimp only
    unfold gμ
    grind
  have hκ0 : ¬(w.b = 0 ∧ -w.a = 0) := fun h => hwL ⟨by grind, h.1⟩
  have hν0 : ¬(u.d = 0 ∧ -u.c = 0) := fun h => hR ⟨by grind, h.1⟩
  rcases affine_iff_of hκ0 hR hκ with ⟨-, hsq⟩ | ⟨hwb, hax⟩
  · rcases affine_iff_of hν0 hwL hν with ⟨huc, -⟩ | ⟨hud, -⟩
    · have huc' : u.c = 0 := by grind
      rw [huc'] at hsq
      exact hR ⟨huc', (domL (by grind : u.d * u.d = 0)).elim id id⟩
    · rw [hud] at hsq
      exact hR ⟨(domL (by grind : u.c * u.c = 0)).elim id id, hud⟩
  · rcases affine_iff_of hν0 hwL hν with ⟨-, hsq⟩ | ⟨hud, -⟩
    · rw [hwb] at hsq
      exact hwL ⟨(domL (by grind : w.a * w.a = 0)).elim id id, hwb⟩
    · -- the remaining case: d = m on the line, and y.c is an injective quadratic in t
      have hwa : w.a ≠ 0 := fun h => hwL ⟨h, hwb⟩
      have huc : u.c ≠ 0 := fun h => hR ⟨h, hud⟩
      have hrd : r.d = mid p := by
        rcases hax with ⟨h, -⟩ | ⟨-, h⟩
        · exact absurd h huc
        · exact h
      have hq : ∀ t, s.a + τ t * w.a = r.a + r.c + (r.c - mid p) * (r.c - mid p) +
          t * (u.a + u.c + 2 * u.c * (r.c - mid p)) + t * t * (u.c * u.c) := by
        intro t
        have e := (hab t).1
        have hd : r.d + t * u.d = mid p := by rw [hud, hrd]; grind
        rw [hd, bsFold_fst, ctr_mid] at e
        simp only [ctr_def] at e
        rw [← e]
        grind
      exact quad_not_inj (mulNZ huc huc) (f := fun t => τ t * w.a)
        (A := r.a + r.c + (r.c - mid p) * (r.c - mid p) - s.a)
        (B := u.a + u.c + 2 * u.c * (r.c - mid p))
        (fun t₁ t₂ h12 => hinj t₁ t₂ (eqL hwa (by grind)))
        (fun t => by have := hq t; grind)

/-! ## No hyperplane survives two steps -/

/-- The core of `two_steps_no_hyperplane`, for a hyperplane whose functional has a nonzero left
half.  Above each right half (Y1, Y2) the hyperplane is a line; one step sends it to the line
through (P1, P2) with direction (h.b, -h.a) in the right half. -/
theorem hyper_core {h η : St p} {c e q1 q2 : Fin p} {P1 P2 : Fin p → Fin p → Fin p}
    (hL : ¬(h.a = 0 ∧ h.b = 0)) (hη : NZ η)
    (hkey : ∀ Y1 Y2 σ,
      dot η (feistelRound ⟨Y1, Y2, P1 Y1 Y2 + σ * h.b, P2 Y1 Y2 + σ * (-h.a)⟩) = e)
    (hΦ : ∀ Y1 Y2, h.a * P1 Y1 Y2 + h.b * P2 Y1 Y2 =
      c - h.c * Y1 - h.d * Y2 + h.a * Y1 + h.b * Y2 + gμ h.a h.b Y1 Y2)
    (hηP : ∀ Y1 Y2, η.a * P1 Y1 Y2 + η.b * P2 Y1 Y2 =
      (c - h.c * Y1 - h.d * Y2) * (η.a * q1 + η.b * q2) + η.a * Y1 + η.b * Y2 +
        gμ η.a η.b Y1 Y2) :
    False := by
  -- it suffices that h.a P1 + h.b P2 is constant: then G is affine on a plane
  suffices hconst : ∀ Y1 Y2, h.a * P1 Y1 Y2 + h.b * P2 Y1 Y2 = h.a * P1 0 0 + h.b * P2 0 0 by
    apply hL
    apply gμ_affine_plane (α := h.a * P1 0 0 + h.b * P2 0 0 - c) (β₁ := h.c - h.a)
      (β₂ := h.d - h.b)
    intro Y1 Y2
    have k := hΦ Y1 Y2
    rw [hconst] at k
    grind
  by_cases hηR : η.c = 0 ∧ η.d = 0
  · exfalso
    apply hη
    obtain ⟨ha, hb⟩ := gμ_affine_plane (μ₁ := η.a) (μ₂ := η.b)
      (α := e - c * (η.a * q1 + η.b * q2)) (β₁ := h.c * (η.a * q1 + η.b * q2) - η.a)
      (β₂ := h.d * (η.a * q1 + η.b * q2) - η.b) (fun Y1 Y2 => by
        have k := hkey Y1 Y2 0
        rw [dot_fr] at k
        dsimp only at k
        rw [hηR.1, hηR.2, gμ_zero] at k
        have k' := hηP Y1 Y2
        grind)
    exact ⟨ha, hb, hηR.1, hηR.2⟩
  have hd0 : ¬(h.b = 0 ∧ -h.a = 0) := fun hz => hL ⟨by grind, hz.1⟩
  -- along each line, η · G is affine
  have hline : ∀ Y1 Y2,
      AffAlong (fun σ => gμ η.c η.d (P1 Y1 Y2 + σ * h.b) (P2 Y1 Y2 + σ * (-h.a))) := by
    intro Y1 Y2
    refine ⟨e - η.a * P1 Y1 Y2 - η.b * P2 Y1 Y2 - η.c * (Y1 + P1 Y1 Y2) - η.d * (Y2 + P2 Y1 Y2),
      -(η.a * h.b - η.b * h.a + η.c * h.b - η.d * h.a), fun σ => ?_⟩
    have k := hkey Y1 Y2 σ
    rw [dot_fr] at k
    dsimp only at k ⊢
    grind
  by_cases hηd : η.d = 0
  · -- η.c ≠ 0: along each line the quadratic and linear coefficients vanish
    have hηc : η.c ≠ 0 := fun h0 => hηR ⟨h0, hηd⟩
    have hE : ∀ Y1 Y2 σ, η.a * (P1 Y1 Y2 + σ * h.b) + η.b * (P2 Y1 Y2 + σ * (-h.a)) +
        η.c * (Y1 + (P1 Y1 Y2 + σ * h.b)) +
        η.c * ((P1 Y1 Y2 + σ * h.b - mid p) * (P1 Y1 Y2 + σ * h.b - mid p) -
          (P2 Y1 Y2 + σ * (-h.a) - mid p) * (P2 Y1 Y2 + σ * (-h.a) - mid p)) = e := by
      intro Y1 Y2 σ
      have k := hkey Y1 Y2 σ
      rw [dot_fr] at k
      dsimp only at k
      rw [hηd, gμ_eq] at k
      simp only [ctr_def] at k
      grind
    have hsq : h.b * h.b = h.a * h.a := by
      have k0 := hE 0 0 0
      have k1 := hE 0 0 1
      have k2 := hE 0 0 (-1)
      have : 2 * η.c * (h.b * h.b - h.a * h.a) = 0 := by grind
      have := cancelL (mulNZ two_ne hηc) this
      grind
    have hb0 : h.b ≠ 0 := by
      intro hb0
      rw [hb0] at hsq
      exact hL ⟨(domL (by grind : h.a * h.a = 0)).elim id id, hb0⟩
    have hlin : ∀ Y1 Y2, 2 * η.c * (h.b * (P1 Y1 Y2 - mid p) + h.a * (P2 Y1 Y2 - mid p)) =
        -(η.a * h.b - η.b * h.a + η.c * h.b) := by
      intro Y1 Y2
      have k1 := hE Y1 Y2 1
      have k2 := hE Y1 Y2 (-1)
      have : 2 * (η.a * h.b - η.b * h.a + η.c * h.b +
          2 * η.c * (h.b * (P1 Y1 Y2 - mid p) + h.a * (P2 Y1 Y2 - mid p))) = 0 := by grind
      have := cancelL two_ne this
      grind
    intro Y1 Y2
    have hK : h.b * P1 Y1 Y2 + h.a * P2 Y1 Y2 = h.b * P1 0 0 + h.a * P2 0 0 := by
      have := eqL (mulNZ two_ne hηc) ((hlin Y1 Y2).trans (hlin 0 0).symm)
      grind
    apply eqL hb0
    calc h.b * (h.a * P1 Y1 Y2 + h.b * P2 Y1 Y2)
        = h.a * (h.b * P1 Y1 Y2) + (h.b * h.b) * P2 Y1 Y2 := by grind
      _ = h.a * (h.b * P1 Y1 Y2 + h.a * P2 Y1 Y2) := by rw [hsq]; grind
      _ = h.a * (h.b * P1 0 0 + h.a * P2 0 0) := by rw [hK]
      _ = h.a * (h.b * P1 0 0) + (h.b * h.b) * P2 0 0 := by rw [hsq]; grind
      _ = h.b * (h.a * P1 0 0 + h.b * P2 0 0) := by grind
  · -- η.d ≠ 0: every line is an axis through the centre, and always the same coordinate
    by_cases hb0 : h.b = 0
    · have ha0 : h.a ≠ 0 := fun h0 => hL ⟨h0, hb0⟩
      have hP1 : ∀ Y1 Y2, P1 Y1 Y2 = mid p := by
        intro Y1 Y2
        rcases affine_iff_of hηR hd0 (hline Y1 Y2) with ⟨h0, -⟩ | ⟨-, ⟨-, hP⟩ | ⟨h0, -⟩⟩
        · exact absurd h0 hηd
        · exact hP
        · exact (ha0 (by grind)).elim
      intro Y1 Y2
      simp only [hP1, hb0]
      grind
    · have hP2 : ∀ Y1 Y2, P2 Y1 Y2 = mid p := by
        intro Y1 Y2
        rcases affine_iff_of hηR hd0 (hline Y1 Y2) with ⟨h0, -⟩ | ⟨-, ⟨h0, -⟩ | ⟨-, hP⟩⟩
        · exact absurd h0 hηd
        · exact absurd h0 hb0
        · exact hP
      have ha0 : h.a = 0 := by
        rcases affine_iff_of hηR hd0 (hline 0 0) with ⟨h0, -⟩ | ⟨-, ⟨h0, -⟩ | ⟨h0, -⟩⟩
        · exact absurd h0 hηd
        · exact absurd h0 hb0
        · grind
      intro Y1 Y2
      simp only [hP2, ha0]
      grind

/-- **Theorem J4 (hyperplanes).**  Two steps map no hyperplane into a hyperplane. -/
theorem two_steps_no_hyperplane {h η : St p} {c e : Fin p} (hh : NZ h) (hη : NZ η)
    (H : ∀ x, dot h x = c → dot η (feistelRound (feistelRound x)) = e) : False := by
  by_cases hL : h.a = 0 ∧ h.b = 0
  · -- x's left half is free, so after one step the right half is free over a fixed left half
    have hR : ¬(h.c = 0 ∧ h.d = 0) := fun hR => hh ⟨hL.1, hL.2, hR.1, hR.2⟩
    obtain ⟨X1, X2, hX⟩ := solve2 hR c
    have key : ∀ Y1 Y2, dot η (feistelRound ⟨X1, X2, Y1, Y2⟩) = e := by
      intro Y1 Y2
      have k := H ⟨Y1 - (bsFold X1 X2).1, Y2 - (bsFold X1 X2).2, X1, X2⟩ (by
        unfold dot; dsimp only; rw [hL.1, hL.2]; grind)
      have hy : feistelRound (⟨Y1 - (bsFold X1 X2).1, Y2 - (bsFold X1 X2).2, X1, X2⟩ : St p) =
          ⟨X1, X2, Y1, Y2⟩ := by
        simp only [feistelRound, St.mk.injEq]; grind
      rwa [hy] at k
    obtain ⟨hc, hd⟩ := gμ_affine_plane (μ₁ := η.c) (μ₂ := η.d) (α := e - η.c * X1 - η.d * X2)
      (β₁ := -(η.a + η.c)) (β₂ := -(η.b + η.d)) (fun Y1 Y2 => by
        have k := key Y1 Y2
        rw [dot_fr] at k
        dsimp only at k
        grind)
    have k0 := key 0 0
    have k1 := key 1 0
    have k2 := key 0 1
    rw [dot_fr, hc, hd, gμ_zero] at k0 k1 k2
    dsimp only at k0 k1 k2
    exact hη ⟨by grind, by grind, hc, hd⟩
  · obtain ⟨q1, q2, hq⟩ := solve2 hL 1
    apply hyper_core (c := c) (e := e) (q1 := q1) (q2 := q2)
      (P1 := fun Y1 Y2 => (c - h.c * Y1 - h.d * Y2) * q1 + (bsFold Y1 Y2).1)
      (P2 := fun Y1 Y2 => (c - h.c * Y1 - h.d * Y2) * q2 + (bsFold Y1 Y2).2) hL hη
    · intro Y1 Y2 σ
      have k := H ⟨(c - h.c * Y1 - h.d * Y2) * q1 + σ * h.b,
        (c - h.c * Y1 - h.d * Y2) * q2 + σ * (-h.a), Y1, Y2⟩ (by
          unfold dot; dsimp only
          calc _ = (c - h.c * Y1 - h.d * Y2) * (h.a * q1 + h.b * q2) + h.c * Y1 + h.d * Y2 := by
                grind
            _ = c := by rw [hq]; grind)
      have hy : feistelRound (⟨(c - h.c * Y1 - h.d * Y2) * q1 + σ * h.b,
          (c - h.c * Y1 - h.d * Y2) * q2 + σ * (-h.a), Y1, Y2⟩ : St p) =
          ⟨Y1, Y2, (c - h.c * Y1 - h.d * Y2) * q1 + (bsFold Y1 Y2).1 + σ * h.b,
            (c - h.c * Y1 - h.d * Y2) * q2 + (bsFold Y1 Y2).2 + σ * (-h.a)⟩ := by
        simp only [feistelRound, St.mk.injEq]; grind
      rwa [hy] at k
    · intro Y1 Y2
      have : (c - h.c * Y1 - h.d * Y2) * (h.a * q1 + h.b * q2) = c - h.c * Y1 - h.d * Y2 := by
        rw [hq]; grind
      unfold gμ
      grind
    · intro Y1 Y2
      unfold gμ
      grind

end MonsterHash.Shape
