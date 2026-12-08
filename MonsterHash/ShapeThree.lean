/-
Theorem J5, first part: the planes for which three Feistel steps reduce to two.

Write x = (h₀, h₁), F(x) = (h₁, h₂), F²(x) = (h₂, h₃), F³(x) = (h₃, h₄), with
h_{k+1} = h_{k-1} + K(h_k) and K the fold.  Suppose three steps map the plane P = r + s u + t v
into the plane Q where the independent functionals η, ζ are constant.  This file proves the
cases that reduce to the two-step results:
* `three_steps_Rfixed`: P's right half is fixed.  Then F(P) is a plane, two steps keep it, so it
  is {b = 0, d = m}, which forces u and v to be dependent.
* `three_steps_Lfixed`: η and ζ see only the left half of F³(x), which is h₃, the right half of
  F²(x).  Then two steps map P into {h₃ = const}, so P is {b = 0, d = m}, on which h₃'s first
  coordinate is not constant.
The other planes, and all lines and hyperplanes, are in `ShapeThreeSteps`.
-/
import MonsterHash.ShapeExact

namespace MonsterHash.Shape
open MonsterHash MonsterHash.Fold MonsterHash.Round

variable {p : Nat} [NeZero p] [Modulus p]

/-- A plane with fixed right half goes to a plane: the image of `pl r u v` is
`pl (F r) u' v'` with u' = (0, 0, u.a, u.b). -/
theorem fr_pl_of {r u v : St p} (huc : u.c = 0) (hud : u.d = 0) (hvc : v.c = 0) (hvd : v.d = 0)
    (s t : Fin p) :
    feistelRound (pl r u v s t) = pl (feistelRound r) ⟨0, 0, u.a, u.b⟩ ⟨0, 0, v.a, v.b⟩ s t := by
  simp only [feistelRound, pl, St.mk.injEq, huc, hud, hvc, hvd]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

/-- **Three steps, right half fixed.**  No plane with fixed right half survives three steps. -/
theorem three_steps_Rfixed {r u v η ζ : St p} {e₁ e₂ : Fin p} (huv : Indep u v)
    (hηζ : Indep η ζ) (hR : u.c = 0 ∧ u.d = 0 ∧ v.c = 0 ∧ v.d = 0)
    (H : ∀ s t, dot η (feistelRound (feistelRound (feistelRound (pl r u v s t)))) = e₁ ∧
      dot ζ (feistelRound (feistelRound (feistelRound (pl r u v s t)))) = e₂) : False := by
  obtain ⟨huc, hud, hvc, hvd⟩ := hR
  have huv' : Indep (⟨0, 0, u.a, u.b⟩ : St p) ⟨0, 0, v.a, v.b⟩ := by
    intro s t h1 h2 h3 h4
    dsimp only at h1 h2 h3 h4
    exact huv s t h3 h4 (by rw [huc, hvc]; grind) (by rw [hud, hvd]; grind)
  obtain ⟨-, -, -, hub, -, hvb⟩ := two_steps_unique (r := feistelRound r) huv' hηζ
    (fun s t => by rw [← fr_pl_of huc hud hvc hvd s t]; exact H s t)
  dsimp only at hub hvb
  obtain ⟨-, h1⟩ := huv.left ⟨huc, hud, hvc, hvd⟩ (θa := 0) (θb := 1) (by rw [hub]; grind)
    (by rw [hvb]; grind)
  exact one_ne h1

/-- On the plane {b = 0, d = m}, two steps give h₃'s first coordinate (F²(x).c) as
c + Y + (Y − m)² with Y = a + c + (c − m)². -/
theorem two_steps_c (a c : Fin p) :
    (feistelRound (feistelRound ⟨a, 0, c, mid p⟩)).c =
      c + (a + ((c - mid p) * (c - mid p) + c)) +
        ((a + ((c - mid p) * (c - mid p) + c) - mid p) *
          (a + ((c - mid p) * (c - mid p) + c) - mid p)) := by
  have hz : (0 : Fin p) + mid p = mid p := by grind
  simp only [feistelRound, fold_snd_mid, hz]
  rw [bsFold_fst, bsFold_fst, ctr_mid]
  simp only [ctr_def]
  grind

/-- **Three steps, Q seeing only the left half.**  If η and ζ have no right half, no plane
survives three steps into the plane they cut out. -/
theorem three_steps_Lfixed {r u v η ζ : St p} {e₁ e₂ : Fin p} (huv : Indep u v)
    (hηζ : Indep η ζ) (hR : η.c = 0 ∧ η.d = 0 ∧ ζ.c = 0 ∧ ζ.d = 0)
    (H : ∀ s t, dot η (feistelRound (feistelRound (feistelRound (pl r u v s t)))) = e₁ ∧
      dot ζ (feistelRound (feistelRound (feistelRound (pl r u v s t)))) = e₂) : False := by
  obtain ⟨hηc, hηd, hζc, hζd⟩ := hR
  -- F³(x)'s left half is F²(x)'s right half, so the latter takes one value on P
  have hL : ∀ s t, η.a * (feistelRound (feistelRound (pl r u v s t))).c +
      η.b * (feistelRound (feistelRound (pl r u v s t))).d = e₁ ∧
      ζ.a * (feistelRound (feistelRound (pl r u v s t))).c +
      ζ.b * (feistelRound (feistelRound (pl r u v s t))).d = e₂ := by
    intro s t
    obtain ⟨h1, h2⟩ := H s t
    unfold dot at h1 h2
    simp only [fr_a, fr_b, hηc, hηd, hζc, hζd] at h1 h2
    exact ⟨by grind, by grind⟩
  -- the two left halves are independent, so z.c and z.d are constant
  have hdet : η.a * ζ.b - η.b * ζ.a ≠ 0 := by
    intro h0
    obtain ⟨α, β, hαβ, k1, k2⟩ := ker2 (p1 := η.a) (p2 := ζ.a) (q1 := η.b) (q2 := ζ.b) (by grind)
    exact hαβ (hηζ α β k1 k2 (by rw [hηc, hζc]; grind) (by rw [hηd, hζd]; grind))
  have hconst : ∀ s t, (feistelRound (feistelRound (pl r u v s t))).c =
      (feistelRound (feistelRound (pl r u v 0 0))).c := by
    intro s t
    obtain ⟨a1, a2⟩ := hL s t
    obtain ⟨b1, b2⟩ := hL 0 0
    apply eqL hdet
    have c1 := (cramer a1 a2).1
    have c2 := (cramer b1 b2).1
    grind
  have hconstd : ∀ s t, (feistelRound (feistelRound (pl r u v s t))).d =
      (feistelRound (feistelRound (pl r u v 0 0))).d := by
    intro s t
    obtain ⟨a1, a2⟩ := hL s t
    obtain ⟨b1, b2⟩ := hL 0 0
    apply eqL hdet
    have c1 := (cramer a1 a2).2
    have c2 := (cramer b1 b2).2
    grind
  -- so two steps keep P: it is {b = 0, d = m}
  obtain ⟨hrb, hrd, hub, hud, hvb, hvd⟩ := two_steps_unique (η := ⟨0, 0, 1, 0⟩) (ζ := ⟨0, 0, 0, 1⟩)
    (e₁ := (feistelRound (feistelRound (pl r u v 0 0))).c)
    (e₂ := (feistelRound (feistelRound (pl r u v 0 0))).d) huv
    (fun c₁ c₂ _ _ h3 h4 => by dsimp only at h3 h4; exact ⟨by grind, by grind⟩)
    (fun s t => ⟨by unfold dot; dsimp only; rw [hconst s t]; grind,
      by unfold dot; dsimp only; rw [hconstd s t]; grind⟩)
  -- on that plane, moving along a changes F²(x).c: contradiction
  obtain ⟨s₀, t₀, h1, h2, h3, h4⟩ : HasA u v := by
    obtain ⟨α, β, hαβ, k1, k2⟩ := ker2 (p1 := u.c) (p2 := v.c) (q1 := u.c) (q2 := v.c) (by grind)
    -- (α, β) annihilates the c-column; choose the combination with a-entry 1
    have hne : α * u.a + β * v.a ≠ 0 := by
      intro h0
      exact hαβ (huv α β h0 (by rw [hub, hvb]; grind) k1 (by rw [hud, hvd]; grind))
    obtain ⟨κ, hκ⟩ := solve hne 1
    exact ⟨κ * α, κ * β, by grind, by rw [hub, hvb]; grind, by grind, by rw [hud, hvd]; grind⟩
  have hx : ∀ τ, pl r u v (0 + τ * s₀) (0 + τ * t₀) =
      ⟨r.a + τ, 0, r.c, mid p⟩ := by
    intro τ
    rw [pl_shift, h1, h2, h3, h4]
    simp only [pl, St.mk.injEq]
    rw [hrb, hrd, hub, hud, hvb, hvd]
    refine ⟨by grind, by grind, by grind, by grind⟩
  have e0 := hconst (0 + 0 * s₀) (0 + 0 * t₀)
  have e1 := hconst (0 + 1 * s₀) (0 + 1 * t₀)
  have em := hconst (0 + (-1) * s₀) (0 + (-1) * t₀)
  rw [hx, two_steps_c] at e0 e1 em
  generalize hY : r.a + 0 + ((r.c - mid p) * (r.c - mid p) + r.c) = Y at e0
  have hY1 : r.a + 1 + ((r.c - mid p) * (r.c - mid p) + r.c) = Y + 1 := by rw [← hY]; grind
  have hYm : r.a + (-1) + ((r.c - mid p) * (r.c - mid p) + r.c) = Y - 1 := by rw [← hY]; grind
  rw [hY1] at e1
  rw [hYm] at em
  -- e1 - e0 = 2 (Y - m + 1) and em - e0 = -2 (Y - m), not both zero
  have d1 : 2 * (Y - mid p + 1) = 0 := by have h := e1.trans e0.symm; grind
  have d2 : 2 * (Y - mid p) = 0 := by have h := em.trans e0.symm; grind
  have k1 := cancelL (two_ne (p := p)) d1
  have k2 := cancelL (two_ne (p := p)) d2
  exact one_ne (p := p) (by grind)

end MonsterHash.Shape
