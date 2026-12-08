/-
Polynomial steps: a coordinate pinned by a cubic, quartic or quadratic whose leading
coefficient cannot vanish.  Coefficient lists were derived with sympy and are checked here
by `grind` from the fold relations (`X_rel`, `Y_rel`).  Signs `s` are the quadrant signs
`sgn x · sgn y` of the fold inputs involved; the count multiplies the number of sign
classes by the degree.
-/
import MonsterHash.Rules

namespace MonsterHash.Rules
open MonsterHash MonsterHash.Fold MonsterHash.Round MonsterHash.Shortcut MonsterHash.TwoRounds
  MonsterHash.RightPairs MonsterHash.CrossMix MonsterHash.Poly MonsterHash.Know

set_option linter.unusedSectionVars false

variable {p : Nat} [NeZero p] [Modulus p]
local notation "F" => Fin p

/-- `grind` for polynomial identities: the ring solver only (no integer arithmetic on `Fin`). -/
macro "ring_grind" : tactic => `(tactic| grind (lia := false) (linarith := false) (hom := false))

/-- Quadrant sign of a fold input. -/
def sg (U : St p) (k : Nat) : F := sgn (X U k) * sgn (Y U k)

theorem sg_sq (U : St p) (k : Nat) : sg U k * sg U k = 1 := sig_sq _ _
theorem sg_pm (U : St p) (k : Nat) : sg U k = 1 ∨ sg U k = -1 := sig_pm _ _

theorem F2_sg (U : St p) (k : Nat) :
    (bsFold (X U k) (Y U k)).2 = 2 * sg U k * ctr (X U k) * ctr (Y U k) + Y U k := by
  rw [bsFold_snd]; unfold sg; grind

/-- The quadrant signs of two fold inputs: four classes. -/
theorem sg2_atMost (a b : Nat) {P : St p → Prop} :
    ∀ U, P U → (fun s : F × F => (s.1 = 1 ∨ s.1 = -1) ∧ (s.2 = 1 ∨ s.2 = -1)) (sg U a, sg U b) :=
  fun U _ => ⟨sg_pm U a, sg_pm U b⟩

theorem mul_ne {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := by
  intro h
  rcases (Modulus.good (p := p)).dom _ _ h with h | h
  · exact ha h
  · exact hb h

theorem sign_ne {s : F} (h : s * s = 1) : s ≠ 0 := by
  intro h0; rw [h0] at h; exact Modulus.one_ne_zero (p := p) (by grind)

theorem eight_s_ne {s v : F} (h1 : s * s = 1) (hv : v ≠ 0) : 8 * s * v ≠ 0 :=
  mul_ne (mul_ne Modulus.eight_ne_zero (sign_ne h1)) hv

theorem four_ab_ne {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) : 4 * a * b ≠ 0 :=
  mul_ne (mul_ne Modulus.four_ne_zero ha) hb

section
variable {P : St p → Prop} {S : List Nat}

/-! ### Cubic, forward: `x` of fold `k+1` from `zs k`, its `y ≠ m`, and `y` two folds on -/

def rcfC (A B v Y3 s1 s2 : F) : List F :=
  let m := Fin.ofNat p (p / 2)
  [2*A*B*s2 + 2*A*s2*v - 2*B*s2*v*v + B - Y3 + 2*m - 2*s2*v*v*v + 2*v,
   4*A*s1*s2*v + 2*B*s2 - 4*s1*s2*v*v*v + 2*s1*v + 2*s2*v,
   2*s2*(B + 2*s1*v + v),
   4*s1*s2*v]

theorem RCf (k : Nat) (hk : k ≤ 2) (h0 : 2 * k ∈ S) (h0' : 2 * k + 1 ∈ S)
    (h1 : 2 * (k + 1) + 1 ∈ S) (h3 : 2 * (k + 3) + 1 ∈ S)
    (hnz : ∀ U, P U → ctr (Y U (k + 1)) ≠ 0) : Fib P S (2 * (k + 1)) (4 * 3) :=
  fib_poly (fun U => (sg U (k + 1), sg U (k + 2))) pm2_atMost (sg2_atMost _ _)
    (fun U => rcfC (X U k) (Y U k) (ctr (Y U (k + 1))) (Y U (k + 3)) (sg U (k + 1)) (sg U (k + 2)))
    (by
      intro U U' _ _ e hc
      simp only [Prod.mk.injEq] at hc
      have e0 := det h0 e
      have e0' := det h0' e
      have e1 := det h1 e
      have e3 := det h3 e
      rw [W_even, W_even] at e0
      rw [W_odd, W_odd] at e0' e1 e3
      rw [e0, e0', e1, e3, hc.1, hc.2])
    (fun U hU => ⟨4 * sg U (k + 1) * sg U (k + 2) * ctr (Y U (k + 1)), by simp [rcfC],
      four_ss_ne (sg_sq U _) (sg_sq U _) (hnz U hU)⟩)
    (fun _ _ => rfl)
    (by
      intro U _
      have r1 : X U (k + 2) = X U k + (bsFold (X U (k + 1)) (Y U (k + 1))).1 := X_rel U k (by omega)
      have r2 : Y U (k + 2) = Y U k + (bsFold (X U (k + 1)) (Y U (k + 1))).2 := Y_rel U k (by omega)
      have r3 : Y U (k + 3) = Y U (k + 1) + (bsFold (X U (k + 2)) (Y U (k + 2))).2 :=
        Y_rel U (k + 1) (by omega)
      rw [bsFold_fst] at r1
      rw [F2_sg] at r2 r3
      have c1 := ctr_add_m (X U (k + 1))
      have c2 := ctr_add_m (Y U (k + 1))
      have c3 := ctr_add_m (X U (k + 2))
      have c4 := ctr_add_m (Y U (k + 2))
      have q1 := sg_sq U (k + 1)
      have q2 := sg_sq U (k + 2)
      rw [W_even]
      simp only [peval, rcfC]
      generalize sg U (k + 1) = s1 at *
      generalize sg U (k + 2) = s2 at *
      generalize ctr (X U (k + 1)) = u at *
      generalize ctr (Y U (k + 1)) = v at *
      generalize ctr (X U (k + 2)) = U2 at *
      generalize ctr (Y U (k + 2)) = V2 at *
      generalize X U (k + 1) = x1 at *
      generalize Y U (k + 1) = y1 at *
      generalize X U (k + 2) = x2 at *
      generalize Y U (k + 2) = y2 at *
      generalize X U k = A at *
      generalize Y U k = B at *
      generalize Y U (k + 3) = Y3 at *
      generalize Fin.ofNat p (p / 2) = m at *
      subst c1 c2 c3 c4
      have hU2 : U2 = A + (u * u - v * v + u) := calc
        U2 = (U2 + m) - m := by grind
        _ = A + (u * u - v * v + (u + m)) - m := by rw [r1]
        _ = A + (u * u - v * v + u) := by grind
      have hV2 : V2 = B + (2 * s1 * u * v + v) := calc
        V2 = (V2 + m) - m := by grind
        _ = B + (2 * s1 * u * v + (v + m)) - m := by rw [r2]
        _ = B + (2 * s1 * u * v + v) := by grind
      subst hU2 hV2 r3
      clear r1 r2
      ring_grind)


/-! ### Cubic, backward: `x` of fold `k+2` from `zs (k+3)`, its `y ≠ m`, and `Y k` -/

def rcbC (A B v Y0 s1 s2 : F) : List F :=
  let m := Fin.ofNat p (p / 2)
  [2*A*B*s2 - 4*A*m*s2 - 2*A*s2*v - 4*B*m*s2 + 2*B*s2*v*v + B + Y0 + 8*m*m*s2 - 4*m*s2*v*v
     + 4*m*s2*v - 2*m - 2*s2*v*v*v - 2*v,
   -2*(2*A*s1*s2*v + B*s2 - 4*m*s1*s2*v - 2*m*s2 + 2*s1*s2*v*v*v + s1*v - s2*v),
   2*s2*(-B + 2*m + 2*s1*v + v),
   4*s1*s2*v]

theorem RCb (k : Nat) (hk : k ≤ 2) (h3 : 2 * (k + 3) ∈ S) (h3' : 2 * (k + 3) + 1 ∈ S)
    (h2 : 2 * (k + 2) + 1 ∈ S) (h0 : 2 * k + 1 ∈ S)
    (hnz : ∀ U, P U → ctr (Y U (k + 2)) ≠ 0) : Fib P S (2 * (k + 2)) (4 * 3) :=
  fib_poly (fun U => (sg U (k + 2), sg U (k + 1))) pm2_atMost (sg2_atMost _ _)
    (fun U => rcbC (X U (k + 3)) (Y U (k + 3)) (ctr (Y U (k + 2))) (Y U k) (sg U (k + 2)) (sg U (k + 1)))
    (by
      intro U U' _ _ e hc
      simp only [Prod.mk.injEq] at hc
      have e3 := det h3 e
      have e3' := det h3' e
      have e2 := det h2 e
      have e0 := det h0 e
      rw [W_even, W_even] at e3
      rw [W_odd, W_odd] at e3' e2 e0
      rw [e3, e3', e2, e0, hc.1, hc.2])
    (fun U hU => ⟨4 * sg U (k + 2) * sg U (k + 1) * ctr (Y U (k + 2)), by simp [rcbC],
      four_ss_ne (sg_sq U _) (sg_sq U _) (hnz U hU)⟩)
    (fun _ _ => rfl)
    (by
      intro U _
      have r1 : X U (k + 3) = X U (k + 1) + (bsFold (X U (k + 2)) (Y U (k + 2))).1 :=
        X_rel U (k + 1) (by omega)
      have r2 : Y U (k + 3) = Y U (k + 1) + (bsFold (X U (k + 2)) (Y U (k + 2))).2 :=
        Y_rel U (k + 1) (by omega)
      have r3 : Y U (k + 2) = Y U k + (bsFold (X U (k + 1)) (Y U (k + 1))).2 := Y_rel U k (by omega)
      rw [bsFold_fst] at r1
      rw [F2_sg] at r2 r3
      have c1 := ctr_add_m (X U (k + 2))
      have c2 := ctr_add_m (Y U (k + 2))
      have c3 := ctr_add_m (X U (k + 1))
      have c4 := ctr_add_m (Y U (k + 1))
      rw [W_even]
      simp only [peval, rcbC]
      generalize sg U (k + 2) = s1 at *
      generalize sg U (k + 1) = s2 at *
      generalize ctr (X U (k + 2)) = u at *
      generalize ctr (Y U (k + 2)) = v at *
      generalize ctr (X U (k + 1)) = U1 at *
      generalize ctr (Y U (k + 1)) = V1 at *
      generalize X U (k + 2) = x2 at *
      generalize Y U (k + 2) = y2 at *
      generalize X U (k + 1) = x1 at *
      generalize Y U (k + 1) = y1 at *
      generalize X U (k + 3) = A at *
      generalize Y U (k + 3) = B at *
      generalize Y U k = Y0 at *
      generalize Fin.ofNat p (p / 2) = m at *
      subst r1 r2
      ring_grind)

/-! ### Quadratic: `y` of fold `k+1` from `X k`, `X (k+1)`, the next `y ≠ m`, and one more -/

def cqfC (A u w Y3 s2 : F) : List F :=
  let m := Fin.ofNat p (p / 2)
  [2*A*s2*w - Y3 + 2*m + 2*s2*u*u*w + 2*s2*u*w + w, 1, -2*s2*w]

theorem CQf (k : Nat) (hk : k ≤ 2) (h0 : 2 * k ∈ S) (h1 : 2 * (k + 1) ∈ S)
    (h2 : 2 * (k + 2) + 1 ∈ S) (h3 : 2 * (k + 3) + 1 ∈ S) :
    Fib P S (2 * (k + 1) + 1) (2 * 2) :=
  fib_poly (fun U => sg U (k + 2)) sgn_atMost (fun U _ => sg_pm U _)
    (fun U => cqfC (X U k) (ctr (X U (k + 1))) (ctr (Y U (k + 2))) (Y U (k + 3)) (sg U (k + 2)))
    (by
      intro U U' _ _ e hc
      have e0 := det h0 e
      have e1 := det h1 e
      have e2 := det h2 e
      have e3 := det h3 e
      rw [W_even, W_even] at e0 e1
      rw [W_odd, W_odd] at e2 e3
      rw [e0, e1, e2, e3, hc])
    (fun _ _ => ⟨1, by simp [cqfC], Modulus.one_ne_zero⟩)
    (fun _ _ => rfl)
    (by
      intro U _
      have r1 : X U (k + 2) = X U k + (bsFold (X U (k + 1)) (Y U (k + 1))).1 := X_rel U k (by omega)
      have r3 : Y U (k + 3) = Y U (k + 1) + (bsFold (X U (k + 2)) (Y U (k + 2))).2 :=
        Y_rel U (k + 1) (by omega)
      rw [bsFold_fst] at r1
      rw [F2_sg] at r3
      have c1 := ctr_add_m (X U (k + 1))
      have c2 := ctr_add_m (Y U (k + 1))
      have c3 := ctr_add_m (X U (k + 2))
      have c4 := ctr_add_m (Y U (k + 2))
      rw [W_odd]
      simp only [peval, cqfC]
      generalize sg U (k + 2) = s2 at *
      generalize ctr (X U (k + 1)) = u at *
      generalize ctr (Y U (k + 1)) = v at *
      generalize ctr (X U (k + 2)) = U2 at *
      generalize ctr (Y U (k + 2)) = w at *
      generalize X U (k + 1) = x1 at *
      generalize Y U (k + 1) = y1 at *
      generalize X U (k + 2) = x2 at *
      generalize Y U (k + 2) = y2 at *
      generalize X U k = A at *
      generalize Y U (k + 3) = Y3 at *
      generalize Fin.ofNat p (p / 2) = m at *
      subst r1 r3
      ring_grind)

/-! ### Preimage: `x` of fold `k+1` from both neighbours (a quartic per quadrant sign) -/

def preC (A B C D s1 : F) : List F :=
  let m := Fin.ofNat p (p / 2)
  [A - B*B + 2*B*D - 2*B*m - C - D*D + 2*D*m - m*m + m,
   4*A*s1 - 4*C*s1 + 4*m*s1 + 1,
   4*A - 4*C + 4*m + 4*s1 + 1,
   4*(s1 + 1),
   4]

theorem preX (k : Nat) (hk : k ≤ 3) (h0 : 2 * k ∈ S) (h0' : 2 * k + 1 ∈ S)
    (h2 : 2 * (k + 2) ∈ S) (h2' : 2 * (k + 2) + 1 ∈ S) : Fib P S (2 * (k + 1)) (2 * 4) :=
  fib_poly (fun U => sg U (k + 1)) sgn_atMost (fun U _ => sg_pm U _)
    (fun U => preC (X U k) (Y U k) (X U (k + 2)) (Y U (k + 2)) (sg U (k + 1)))
    (by
      intro U U' _ _ e hc
      have e0 := det h0 e
      have e0' := det h0' e
      have e2 := det h2 e
      have e2' := det h2' e
      rw [W_even, W_even] at e0 e2
      rw [W_odd, W_odd] at e0' e2'
      rw [e0, e0', e2, e2', hc])
    (fun _ _ => ⟨4, by simp [preC], Modulus.four_ne_zero⟩)
    (fun _ _ => rfl)
    (by
      intro U _
      have r1 : X U (k + 2) = X U k + (bsFold (X U (k + 1)) (Y U (k + 1))).1 := X_rel U k hk
      have r2 : Y U (k + 2) = Y U k + (bsFold (X U (k + 1)) (Y U (k + 1))).2 := Y_rel U k hk
      rw [bsFold_fst] at r1
      rw [F2_sg] at r2
      have c1 := ctr_add_m (X U (k + 1))
      have c2 := ctr_add_m (Y U (k + 1))
      have q := sg_sq U (k + 1)
      rw [W_even]
      simp only [peval, preC]
      generalize sg U (k + 1) = s1 at *
      generalize ctr (X U (k + 1)) = u at *
      generalize ctr (Y U (k + 1)) = v at *
      generalize X U (k + 1) = x1 at *
      generalize Y U (k + 1) = y1 at *
      generalize X U k = A at *
      generalize Y U k = B at *
      generalize X U (k + 2) = C at *
      generalize Y U (k + 2) = D at *
      generalize Fin.ofNat p (p / 2) = m at *
      subst r1 r2 c1 c2
      ring_grind)

/-! ### N-fold quartic, backward: fold `k+2`'s input from `zs (k+3)`, `Y (k+1) ≠ m`, `Y k` -/

def nq1C (A B v1 Y0 s1 s2 : F) : List F :=
  let m := Fin.ofNat p (p / 2)
  [-2*A*s2*v1 - 2*B*B*s2*v1 + 8*B*m*s2*v1 + 4*B*s2*v1*v1 + B - Y0 - 8*m*m*s2*v1
     - 8*m*s2*v1*v1 + 4*m*s2*v1 - 2*m - 2*s2*v1*v1*v1 - 2*v1,
   2*(-4*A*s1*s2*v1 + B*s1 - 2*Y0*s1 + 8*m*s1*s2*v1 - 2*m*s1 - 3*s1*v1 + s2*v1),
   2*(-4*A*s2*v1 - 2*Y0 + 8*m*s2*v1 + 4*s1*s2*v1 + s2*v1 - 2*v1),
   8*s2*v1*(s1 + 1),
   8*s2*v1]

theorem NQb1 (k : Nat) (hk : k ≤ 2) (h3 : 2 * (k + 3) ∈ S) (h3' : 2 * (k + 3) + 1 ∈ S)
    (h1 : 2 * (k + 1) + 1 ∈ S) (h0 : 2 * k + 1 ∈ S)
    (hnz : ∀ U, P U → ctr (Y U (k + 1)) ≠ 0) : Fib P S (2 * (k + 2)) (4 * 4) :=
  fib_poly (fun U => (sg U (k + 2), sg U (k + 1))) pm2_atMost (sg2_atMost _ _)
    (fun U => nq1C (X U (k + 3)) (Y U (k + 3)) (ctr (Y U (k + 1))) (Y U k) (sg U (k + 2)) (sg U (k + 1)))
    (by
      intro U U' _ _ e hc
      simp only [Prod.mk.injEq] at hc
      have e3 := det h3 e
      have e3' := det h3' e
      have e1 := det h1 e
      have e0 := det h0 e
      rw [W_even, W_even] at e3
      rw [W_odd, W_odd] at e3' e1 e0
      rw [e3, e3', e1, e0, hc.1, hc.2])
    (fun U hU => ⟨8 * sg U (k + 1) * ctr (Y U (k + 1)), by simp [nq1C],
      eight_s_ne (sg_sq U _) (hnz U hU)⟩)
    (fun _ _ => rfl)
    (by
      intro U _
      have r1 : X U (k + 3) = X U (k + 1) + (bsFold (X U (k + 2)) (Y U (k + 2))).1 :=
        X_rel U (k + 1) (by omega)
      have r2 : Y U (k + 3) = Y U (k + 1) + (bsFold (X U (k + 2)) (Y U (k + 2))).2 :=
        Y_rel U (k + 1) (by omega)
      have r3 : Y U (k + 2) = Y U k + (bsFold (X U (k + 1)) (Y U (k + 1))).2 := Y_rel U k (by omega)
      rw [bsFold_fst] at r1
      rw [F2_sg] at r2 r3
      have c1 := ctr_add_m (X U (k + 2))
      have c2 := ctr_add_m (Y U (k + 2))
      have c3 := ctr_add_m (X U (k + 1))
      have c4 := ctr_add_m (Y U (k + 1))
      have q1 := sg_sq U (k + 2)
      have q2 := sg_sq U (k + 1)
      rw [W_even]
      simp only [peval, nq1C]
      generalize sg U (k + 2) = s1 at *
      generalize sg U (k + 1) = s2 at *
      generalize ctr (X U (k + 2)) = u at *
      generalize ctr (Y U (k + 2)) = v at *
      generalize ctr (X U (k + 1)) = U1 at *
      generalize ctr (Y U (k + 1)) = v1 at *
      generalize X U (k + 2) = x2 at *
      generalize Y U (k + 2) = y2 at *
      generalize X U (k + 1) = x1 at *
      generalize Y U (k + 1) = y1 at *
      generalize X U (k + 3) = A at *
      generalize Y U (k + 3) = B at *
      generalize Y U k = Y0 at *
      generalize Fin.ofNat p (p / 2) = m at *
      subst r1 r2 c1 c3 c4
      ring_grind)

def nq2C (u A v1 Y0 s2 : F) : List F :=
  let m := Fin.ofNat p (p / 2)
  [-2*A*s2*v1 - Y0 + 4*m*s2*v1 + 2*s2*u*u*v1 + 2*s2*u*v1 - v1, 1, -2*s2*v1]

theorem NQb2 (k : Nat) (hk : k ≤ 2) (h2 : 2 * (k + 2) ∈ S) (h3 : 2 * (k + 3) ∈ S)
    (h1 : 2 * (k + 1) + 1 ∈ S) (h0 : 2 * k + 1 ∈ S) : Fib P S (2 * (k + 2) + 1) (2 * 2) :=
  fib_poly (fun U => sg U (k + 1)) sgn_atMost (fun U _ => sg_pm U _)
    (fun U => nq2C (ctr (X U (k + 2))) (X U (k + 3)) (ctr (Y U (k + 1))) (Y U k) (sg U (k + 1)))
    (by
      intro U U' _ _ e hc
      have e2 := det h2 e
      have e3 := det h3 e
      have e1 := det h1 e
      have e0 := det h0 e
      rw [W_even, W_even] at e2 e3
      rw [W_odd, W_odd] at e1 e0
      rw [e2, e3, e1, e0, hc])
    (fun _ _ => ⟨1, by simp [nq2C], Modulus.one_ne_zero⟩)
    (fun _ _ => rfl)
    (by
      intro U _
      have r1 : X U (k + 3) = X U (k + 1) + (bsFold (X U (k + 2)) (Y U (k + 2))).1 :=
        X_rel U (k + 1) (by omega)
      have r3 : Y U (k + 2) = Y U k + (bsFold (X U (k + 1)) (Y U (k + 1))).2 := Y_rel U k (by omega)
      rw [bsFold_fst] at r1
      rw [F2_sg] at r3
      have c1 := ctr_add_m (X U (k + 2))
      have c2 := ctr_add_m (Y U (k + 2))
      have c3 := ctr_add_m (X U (k + 1))
      have c4 := ctr_add_m (Y U (k + 1))
      rw [W_odd]
      simp only [peval, nq2C]
      generalize sg U (k + 1) = s2 at *
      generalize ctr (X U (k + 2)) = u at *
      generalize ctr (Y U (k + 2)) = v at *
      generalize ctr (X U (k + 1)) = U1 at *
      generalize ctr (Y U (k + 1)) = v1 at *
      generalize X U (k + 2) = x2 at *
      generalize Y U (k + 2) = y2 at *
      generalize X U (k + 1) = x1 at *
      generalize Y U (k + 1) = y1 at *
      generalize X U (k + 3) = A at *
      generalize Y U k = Y0 at *
      generalize Fin.ofNat p (p / 2) = m at *
      subst r1 r3
      ring_grind)


/-! ### The cross-mix fold reads `y₃ = m`: then `F₂(x₃, m) = m`, so `y₄ - y₂ = m` -/

theorem Mstep (h9 : 9 ∈ S) (h11 : 11 ∈ S) (hm : ∀ U, P U → ctr (Y U 4) = 0) : Fib P S 7 1 := by
  apply fib_one
  intro U U' hU hU' e
  have e9 : Y U 4 = Y U' 4 := det h9 e
  have e11 : Y U 5 = Y U' 5 := det h11 e
  have r : Y U 5 = Y U 3 + (bsFold (X U 4) (Y U 4)).2 := Y_rel U 3 (by omega)
  have r' : Y U' 5 = Y U' 3 + (bsFold (X U' 4) (Y U' 4)).2 := Y_rel U' 3 (by omega)
  rw [F2_sg] at r r'
  have m1 := hm U hU
  have m2 := hm U' hU'
  show Y U 3 = Y U' 3
  rw [m1] at r
  rw [m2] at r'
  grind

/-! ### Fold 2 sees nothing between two horizontal lines (the YYNY trails) -/

def ynyP (m Yo v2 v4 Y5 s1 s2 s3 : F) : List F :=
  [-v2*v4*(m + v2 - v4)*(m + v2 - v4),
   2*v2*v4*(s2 - 1)*(m + v2 - v4),
   2*Y5*s3*v2 + 2*Yo*s1*v4 - 4*m*s3*v2 - 4*m*v2*v4 + 2*s1*v2*v4 + 2*s2*v2*v4 - 2*s3*v2*v4 - v2*v4,
   -2*(s1*v4 + s3*v2),
   4*v2*v4]

/-- The elimination behind the YYNY count, as pure algebra. -/
theorem yny_alg {m Yo v2 v4 Y5 s1 s2 s3 u2 u3 u4 t : F} (q1 : s1 * s1 = 1) (q2 : s2 * s2 = 1)
    (q3 : s3 * s3 = 1) (hA : 2 * s1 * u2 * v2 = t - Yo - v2)
    (hB : 2 * s3 * u4 * v4 = Y5 - t - v4 - 2 * m) (hC : 2 * s2 * u3 * t + t = v4 - v2 - m)
    (hD : u4 - u2 = u3 * u3 + u3 - t * t + m) :
    peval (ynyP m Yo v2 v4 Y5 s1 s2 s3) t = 0 := by
  have hu3 : 2 * u3 * t = s2 * (v4 - v2 - m - t) := by
    have e : s2 * (2 * s2 * u3 * t) = s2 * (v4 - v2 - m - t) := by rw [← hC]; ring_grind
    rw [← e]; clear hA hB hD e q1 q3; ring_grind
  have hu4 : 2 * u4 * v4 = s3 * (Y5 - t - v4 - 2 * m) := by
    have e : s3 * (2 * s3 * u4 * v4) = s3 * (Y5 - t - v4 - 2 * m) := by rw [hB]
    rw [← e]; clear hA hC hD hu3 e q1 q2; ring_grind
  have hu2 : 2 * u2 * v2 = s1 * (t - Yo - v2) := by
    have e : s1 * (2 * s1 * u2 * v2) = s1 * (t - Yo - v2) := by rw [hA]
    rw [← e]; clear hB hC hD hu3 hu4 e q2 q3; ring_grind
  have k1 : 4 * v2 * v4 * t * t * u4 = 2 * v2 * t * t * (s3 * (Y5 - t - v4 - 2 * m)) := by
    rw [← hu4]; clear hA hB hC hD hu2 hu3 hu4 q1 q2 q3; ring_grind
  have k2 : 4 * v2 * v4 * t * t * u2 = 2 * v4 * t * t * (s1 * (t - Yo - v2)) := by
    rw [← hu2]; clear hA hB hC hD hu2 hu3 hu4 k1 q1 q2 q3; ring_grind
  have k3 : 4 * t * t * (u3 * u3) = (s2 * (v4 - v2 - m - t)) * (s2 * (v4 - v2 - m - t)) := by
    rw [← hu3]; clear hA hB hC hD hu2 hu3 hu4 k1 k2 q1 q2 q3; ring_grind
  have k4 : 4 * t * t * u3 = 2 * t * (s2 * (v4 - v2 - m - t)) := by
    rw [← hu3]; clear hA hB hC hD hu2 hu3 hu4 k1 k2 k3 q1 q2 q3; ring_grind
  have key : 4 * v2 * v4 * t * t * u4 - 4 * v2 * v4 * t * t * u2 =
      v2 * v4 * (4 * t * t * (u3 * u3)) + v2 * v4 * (4 * t * t * u3)
        - 4 * v2 * v4 * t * t * (t * t - m) := by
    have e : 4 * v2 * v4 * t * t * (u4 - u2) = 4 * v2 * v4 * t * t * (u3 * u3 + u3 - t * t + m) := by
      rw [hD]
    clear hA hB hC hu2 hu3 hu4 k1 k2 k3 k4 q1 q2 q3 hD
    ring_grind
  rw [k1, k2, k3, k4] at key
  simp only [peval, ynyP]
  clear hA hB hC hD hu2 hu3 hu4 k1 k2 k3 k4 q1 q3
  ring_grind

theorem YNYstep (h3 : 3 ∈ S) (h5 : 5 ∈ S) (h9 : 9 ∈ S) (h11 : 11 ∈ S)
    (nz2 : ∀ U, P U → ctr (Y U 2) ≠ 0) (nz4 : ∀ U, P U → ctr (Y U 4) ≠ 0) : Fib P S 7 (8 * 4) :=
  fib_poly (fun U => (sg U 2, sg U 3, sg U 4)) pm3_atMost
    (fun U _ => ⟨sg_pm U _, sg_pm U _, sg_pm U _⟩)
    (fun U => ynyP (Fin.ofNat p (p / 2)) (Y U 1) (ctr (Y U 2)) (ctr (Y U 4)) (Y U 5)
      (sg U 2) (sg U 3) (sg U 4))
    (by
      intro U U' _ _ e hc
      simp only [Prod.mk.injEq] at hc
      have e3 : Y U 1 = Y U' 1 := det h3 e
      have e5 : Y U 2 = Y U' 2 := det h5 e
      have e9 : Y U 4 = Y U' 4 := det h9 e
      have e11 : Y U 5 = Y U' 5 := det h11 e
      rw [e3, e5, e9, e11, hc.1, hc.2.1, hc.2.2])
    (fun U hU => ⟨4 * ctr (Y U 2) * ctr (Y U 4), by simp [ynyP], four_ab_ne (nz2 U hU) (nz4 U hU)⟩)
    (fun _ _ => rfl)
    (by
      intro U _
      have ra : Y U 3 = Y U 1 + (bsFold (X U 2) (Y U 2)).2 := Y_rel U 1 (by omega)
      have rb : Y U 4 = Y U 2 + (bsFold (X U 3) (Y U 3)).2 := Y_rel U 2 (by omega)
      have rc : Y U 5 = Y U 3 + (bsFold (X U 4) (Y U 4)).2 := Y_rel U 3 (by omega)
      have rd : X U 4 = X U 2 + (bsFold (X U 3) (Y U 3)).1 := X_rel U 2 (by omega)
      rw [F2_sg] at ra rb rc
      rw [bsFold_fst] at rd
      have c2 := ctr_add_m (X U 2)
      have c3 := ctr_add_m (Y U 2)
      have c4 := ctr_add_m (X U 3)
      have c5 := ctr_add_m (Y U 3)
      have c6 := ctr_add_m (X U 4)
      have c7 := ctr_add_m (Y U 4)
      have q1 := sg_sq U 2
      have q2 := sg_sq U 3
      have q3 := sg_sq U 4
      show peval _ (ctr (Y U 3)) = 0
      generalize sg U 2 = s1 at *
      generalize sg U 3 = s2 at *
      generalize sg U 4 = s3 at *
      generalize ctr (X U 2) = u2 at *
      generalize ctr (Y U 2) = v2 at *
      generalize ctr (X U 3) = u3 at *
      generalize ctr (Y U 3) = t at *
      generalize ctr (X U 4) = u4 at *
      generalize ctr (Y U 4) = v4 at *
      generalize X U 2 = x2 at *
      generalize Y U 2 = y2 at *
      generalize X U 3 = x3 at *
      generalize Y U 3 = y3 at *
      generalize X U 4 = x4 at *
      generalize Y U 4 = y4 at *
      generalize Y U 1 = Yo at *
      generalize Y U 5 = Y5 at *
      generalize Fin.ofNat p (p / 2) = m at *
      subst c2 c3 c4 c5 c6 c7
      apply yny_alg (u2 := u2) (u3 := u3) (u4 := u4) q1 q2 q3
      · clear rb rc rd q1 q2 q3; ring_grind
      · clear ra rb rd q1 q2 q3; ring_grind
      · clear ra rc rd q1 q2 q3; ring_grind
      · clear ra rb rc q1 q2 q3; ring_grind)

/-! ### Two column equations sharing one unknown (YNSX, YXSN, YXSX through a `Y` cross-mix) -/

def col2C (u2 u4 c Y1 Y3 Y5 s2 s4 : F) : List F :=
  let m := Fin.ofNat p (p / 2)
  if 2 * s2 * u2 + 1 = 0 then [2*s4*u4*c + c + m + Y3 - Y5, 2*s4*u4 + 1]
  else [m + Y1 - Y3, 2*s2*u2 + 1]

theorem col2step (h3 : 3 ∈ S) (h4 : 4 ∈ S) (h6 : 6 ∈ S) (h7 : 7 ∈ S) (h8 : 8 ∈ S) (h11 : 11 ∈ S)
    (hY : ∀ U, P U → Y U 1 = Y U 5) : Fib P S 5 (4 * 1) :=
  fib_poly (fun U => (sg U 2, sg U 4)) pm2_atMost (sg2_atMost _ _)
    (fun U => col2C (ctr (X U 2)) (ctr (X U 4)) (bsFold (X U 3) (Y U 3)).2 (Y U 1) (Y U 3) (Y U 5)
      (sg U 2) (sg U 4))
    (by
      intro U U' _ _ e hc
      simp only [Prod.mk.injEq] at hc
      have e3 : Y U 1 = Y U' 1 := det h3 e
      have e4 : X U 2 = X U' 2 := det h4 e
      have e6 : X U 3 = X U' 3 := det h6 e
      have e7 : Y U 3 = Y U' 3 := det h7 e
      have e8 : X U 4 = X U' 4 := det h8 e
      have e11 : Y U 5 = Y U' 5 := det h11 e
      rw [e3, e4, e6, e7, e8, e11, hc.1, hc.2])
    (by
      intro U hU
      have ra : Y U 3 = Y U 1 + (bsFold (X U 2) (Y U 2)).2 := Y_rel U 1 (by omega)
      have rb : Y U 4 = Y U 2 + (bsFold (X U 3) (Y U 3)).2 := Y_rel U 2 (by omega)
      have rc : Y U 5 = Y U 3 + (bsFold (X U 4) (Y U 4)).2 := Y_rel U 3 (by omega)
      rw [F2_sg] at ra rc
      have c3 := ctr_add_m (Y U 2)
      have c7 := ctr_add_m (Y U 4)
      have hm := (Modulus.good (p := p)).two_mul_half
      have hy := hY U hU
      unfold col2C
      by_cases h : 2 * sg U 2 * ctr (X U 2) + 1 = 0
      · rw [if_pos h]
        refine ⟨2 * sg U 4 * ctr (X U 4) + 1, by simp, ?_⟩
        intro h'
        generalize sg U 2 = s2 at *
        generalize sg U 4 = s4 at *
        generalize ctr (X U 2) = u2 at *
        generalize ctr (X U 4) = u4 at *
        generalize ctr (Y U 2) = v2 at *
        generalize ctr (Y U 4) = v4 at *
        generalize (bsFold (X U 3) (Y U 3)).2 = c at *
        generalize Y U 1 = Y1 at *
        generalize Y U 2 = Y2 at *
        generalize Y U 3 = Y3 at *
        generalize Y U 4 = Y4 at *
        generalize Y U 5 = Y5 at *
        generalize Fin.ofNat p (p / 2) = m at *
        have e1 : Y3 = Y1 + m := by
          have : Y3 = Y1 + (2 * s2 * u2 + 1) * v2 + m := by ring_grind
          rw [this, h]; ring_grind
        have e2 : Y5 = Y3 + m := by
          have : Y5 = Y3 + (2 * s4 * u4 + 1) * v4 + m := by ring_grind
          rw [this, h']; ring_grind
        have : (-1 : F) = 0 := by rw [← hm]; ring_grind
        exact absurd this Modulus.neg_one_ne_zero
      · rw [if_neg h]
        exact ⟨2 * sg U 2 * ctr (X U 2) + 1, by simp, h⟩)
    (by
      intro U _
      unfold col2C
      split <;> rfl)
    (by
      intro U _
      have ra : Y U 3 = Y U 1 + (bsFold (X U 2) (Y U 2)).2 := Y_rel U 1 (by omega)
      have rb : Y U 4 = Y U 2 + (bsFold (X U 3) (Y U 3)).2 := Y_rel U 2 (by omega)
      have rc : Y U 5 = Y U 3 + (bsFold (X U 4) (Y U 4)).2 := Y_rel U 3 (by omega)
      rw [F2_sg] at ra rc
      have c3 := ctr_add_m (Y U 2)
      have c7 := ctr_add_m (Y U 4)
      show peval (col2C _ _ _ _ _ _ _ _) (ctr (Y U 2)) = 0
      unfold col2C
      generalize sg U 2 = s2 at *
      generalize sg U 4 = s4 at *
      generalize ctr (X U 2) = u2 at *
      generalize ctr (X U 4) = u4 at *
      generalize ctr (Y U 2) = v2 at *
      generalize ctr (Y U 4) = v4 at *
      generalize (bsFold (X U 3) (Y U 3)).2 = c at *
      generalize Y U 1 = Y1 at *
      generalize Y U 2 = Y2 at *
      generalize Y U 3 = Y3 at *
      generalize Y U 4 = Y4 at *
      generalize Y U 5 = Y5 at *
      generalize Fin.ofNat p (p / 2) = m at *
      split <;> simp only [peval] <;> ring_grind)

end

end MonsterHash.Rules
