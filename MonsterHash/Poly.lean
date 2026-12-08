/-
Root bounds: a polynomial over `𝔽_p` with a nonzero coefficient and `n` coefficients
has at most `n - 1` roots.  Coefficients are a list, constant term first;
`peval [c₀, c₁, …] t = c₀ + t (c₁ + t (…))`.

Proof: the divided difference `dd r q` satisfies `q(t) - q(r) = (t - r)·(dd r q)(t)`
and has one coefficient fewer.  If `q` had as many distinct roots as coefficients,
`dd r q` would vanish at all the other roots, so by induction all its coefficients
are zero, and then so are `q`'s.
-/
import MonsterHash.CrossMix

namespace MonsterHash.Poly
open MonsterHash MonsterHash.Fold MonsterHash.Round MonsterHash.RightPairs

set_option linter.unusedSectionVars false

variable {p : Nat} [NeZero p] [Modulus p]
local notation "F" => Fin p

/-- `peval [c₀, c₁, …, cₙ] t = c₀ + c₁ t + ⋯ + cₙ tⁿ` (Horner form). -/
def peval : List F → F → F
  | [], _ => 0
  | c :: cs, t => c + t * peval cs t

/-- Divided difference at `r`: one coefficient fewer. -/
def dd (r : F) : List F → List F
  | [] => []
  | [_] => []
  | _ :: c' :: cs => peval (c' :: cs) r :: dd r (c' :: cs)

theorem dd_spec (r t : F) : ∀ q : List F, peval q t - peval q r = (t - r) * peval (dd r q) t
  | [] => by simp only [peval, dd]; grind
  | [c] => by simp only [peval, dd]; grind
  | c :: c' :: cs => by
    have ih := dd_spec r t (c' :: cs)
    simp only [peval, dd] at ih ⊢
    generalize peval cs t = Pt at *
    generalize peval cs r = Pr at *
    generalize peval (dd r (c' :: cs)) t = D at *
    have e : c' + t * Pt = (c' + r * Pr) + (t - r) * D := by grind
    rw [e]
    grind

theorem dd_length (r : F) : ∀ q : List F, (dd r q).length = q.length - 1
  | [] => rfl
  | [_] => rfl
  | _ :: c' :: cs => by
    simp only [dd, List.length_cons]
    rw [dd_length r (c' :: cs)]
    simp

theorem allzero_of_dd (r : F) : ∀ q : List F, peval q r = 0 → (∀ x ∈ dd r q, x = 0) →
    ∀ x ∈ q, x = 0
  | [], _, _ => by simp
  | [c], h, _ => by
    simp only [peval] at h
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx; grind
  | c :: c' :: cs, h, hd => by
    simp only [dd, List.mem_cons] at hd
    have h1 : peval (c' :: cs) r = 0 := hd _ (Or.inl rfl)
    have h2 := allzero_of_dd r (c' :: cs) h1 (fun x hx => hd x (Or.inr hx))
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · simp only [peval] at h h1
      grind
    · exact h2 x hx

/-- As many distinct roots as coefficients forces every coefficient to vanish. -/
theorem allzero_of_roots : ∀ (n : Nat) (q : List F), q.length = n → ∀ l : List F, l.Nodup →
    (∀ t ∈ l, peval q t = 0) → q.length ≤ l.length → ∀ x ∈ q, x = 0
  | 0, q, hn, _, _, _, _ => by
    intro x hx
    have := List.length_pos_of_mem hx
    omega
  | n + 1, q, hn, l, hl, hroot, hlen => by
    match l, hl, hroot, hlen with
    | [], _, _, hlen => simp only [List.length_nil] at hlen; omega
    | r :: l', hl, hroot, hlen =>
      have hr : peval q r = 0 := hroot r (by simp)
      have hnd := (List.nodup_cons.1 hl)
      apply allzero_of_dd r q hr
      apply allzero_of_roots n (dd r q) (by rw [dd_length]; omega) l' hnd.2
      · intro t ht
        have hq : peval q t = 0 := hroot t (by simp [ht])
        have hs := dd_spec r t q
        have htr : t - r ≠ 0 := by
          intro h0
          apply hnd.1
          have : t = r := by grind
          rw [← this]; exact ht
        rw [hq, hr] at hs
        have h0 : (t - r) * peval (dd r q) t = 0 := by grind
        exact (Modulus.good (p := p)).cancel htr h0
      · rw [dd_length]; simp at hlen; omega

/-- **Root bound.** A polynomial with `n` coefficients, not all zero, has at most
`n - 1` roots. -/
theorem roots_le {q : List F} (hq : ∃ x ∈ q, x ≠ 0) :
    AtMost (fun t => peval q t = 0) (q.length - 1) := by
  intro l hl hall
  apply Classical.byContradiction
  intro hlt
  obtain ⟨x, hx, hx0⟩ := hq
  exact hx0 (allzero_of_roots q.length q rfl l hl hall (by omega) x hx)

theorem linear_roots {c₀ c₁ : F} (h : c₁ ≠ 0) : AtMost (fun t => c₀ + t * c₁ = 0) 1 := by
  have := roots_le (q := [c₀, c₁]) ⟨c₁, by simp, h⟩
  exact this.mono (fun t ht => by simp only [peval]; grind)

theorem quadratic_roots {c₀ c₁ c₂ : F} (h : c₂ ≠ 0) :
    AtMost (fun t => c₀ + t * (c₁ + t * c₂) = 0) 2 := by
  have := roots_le (q := [c₀, c₁, c₂]) ⟨c₂, by simp, h⟩
  exact this.mono (fun t ht => by simp only [peval]; grind)

theorem cubic_roots {c₀ c₁ c₂ c₃ : F} (h : c₃ ≠ 0) :
    AtMost (fun t => c₀ + t * (c₁ + t * (c₂ + t * c₃)) = 0) 3 := by
  have := roots_le (q := [c₀, c₁, c₂, c₃]) ⟨c₃, by simp, h⟩
  exact this.mono (fun t ht => by simp only [peval]; grind)

theorem quartic_roots {c₀ c₁ c₂ c₃ c₄ : F} (h : c₄ ≠ 0) :
    AtMost (fun t => c₀ + t * (c₁ + t * (c₂ + t * (c₃ + t * c₄))) = 0) 4 := by
  have := roots_le (q := [c₀, c₁, c₂, c₃, c₄]) ⟨c₄, by simp, h⟩
  exact this.mono (fun t ht => by simp only [peval]; grind)

end MonsterHash.Poly
