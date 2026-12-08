/-
**Theorem G.**  Every one-round trail whose cross-mix fold sees a difference has at most
1536 right pairs (through the Feistel step and the cross-mix's fold; the XORs can only
remove pairs).  The case tree below is generated (`gentree.py`): it splits the four
Feistel folds and the cross-mix fold by type (no difference / vertical mirror line /
horizontal mirror line / small), closes contradictory type combinations by linear
algebra on the differences, and sends every other combination to a certificate in
`Certs.lean`.
-/
import MonsterHash.Certs

namespace MonsterHash.TheoremG
open MonsterHash MonsterHash.Fold MonsterHash.Round MonsterHash.Shortcut MonsterHash.TwoRounds
  MonsterHash.RightPairs MonsterHash.CrossMix MonsterHash.Poly MonsterHash.Know MonsterHash.Rules
  MonsterHash.ThroughXM MonsterHash.Certs

set_option linter.unusedSectionVars false
-- the case tree unfolds the same list of fold types everywhere; not every branch uses all of them
set_option linter.unusedSimpArgs false

variable {p : Nat} [NeZero p] [Modulus p]
local notation "F" => Fin p

/-- The trail's differences, as linear equations (all definitional). -/
theorem trail_eqs (τ : Trail p) :
    τ.D₁.a = τ.Δ.c ∧ τ.D₁.b = τ.Δ.d ∧ τ.D₁.c = τ.Δ.a + τ.e₀.1 ∧ τ.D₁.d = τ.Δ.b + τ.e₀.2 ∧
    τ.D₂.a = τ.D₁.c ∧ τ.D₂.b = τ.D₁.d ∧ τ.D₂.c = τ.D₁.a + τ.e₁.1 ∧ τ.D₂.d = τ.D₁.b + τ.e₁.2 ∧
    τ.D₃.a = τ.D₂.c ∧ τ.D₃.b = τ.D₂.d ∧ τ.D₃.c = τ.D₂.a + τ.e₂.1 ∧ τ.D₃.d = τ.D₂.b + τ.e₂.2 ∧
    τ.D₄.a = τ.D₃.c ∧ τ.D₄.b = τ.D₃.d ∧ τ.D₄.c = τ.D₃.a + τ.e₃.1 ∧ τ.D₄.d = τ.D₃.b + τ.e₃.2 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

set_option maxHeartbeats 4000000 in
/-- **Theorem G.**  For every Feistel trail `τ` whose cross-mix fold sees a difference and
every output difference `e₄` of that fold, at most 1536 states follow `τ` through the
Feistel step and the cross-mix's fold. -/
theorem through_crossmix (τ : Trail p) (e₄ : F × F) (hact : ¬(τ.D₄.b = 0 ∧ τ.D₄.d = 0)) :
    AtMost (FollowsXM τ e₄) 1536 := by
  intro L hL hall
  match L, hL, hall with
  | [], _, _ => simp
  | U₀ :: rest, hL, hall =>
    have hU₀ := hall U₀ (by simp)
    have s0 := sol0 hU₀
    have s1 := sol1 hU₀
    have s2 := sol2 hU₀
    have s3 := sol3 hU₀
    have lv0 := live_of_sol s0
    have lv1 := live_of_sol s1
    have lv2 := live_of_sol s2
    have lv3 := live_of_sol s3
    obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16⟩ := trail_eqs τ
    rcases fold_type (live_of_sol s0) with t0 | t0 | t0 | t0
    · rcases fold_type (live_of_sol s1) with t1 | t1 | t1 | t1
      · exfalso
        simp only [Small, Mirror, HLine, VLine, NoDiff, XmS, XmX, XmY] at t0 t1
        grind
      · rcases fold_type (live_of_sol s2) with t2 | t2 | t2 | t2
        · exfalso
          simp only [Small, Mirror, HLine, VLine, NoDiff, XmS, XmX, XmY] at t0 t1 t2
          first | grind | (have mt1 := Modulus.two_three_mul_ne t1.2.1; grind)
        · rcases fold_type (live_of_sol s3) with t3 | t3 | t3 | t3
          · exfalso
            simp only [Small, Mirror, HLine, VLine, NoDiff, XmS, XmX, XmY] at t0 t1 t2 t3
            first | grind | (have mt1 := Modulus.two_three_mul_ne t1.2.1; have mt2 := Modulus.two_three_mul_ne t2.2.1; grind)
          · exfalso
            simp only [Small, Mirror, HLine, VLine, NoDiff, XmS, XmX, XmY] at t0 t1 t2 t3
            first | grind | (have mt1 := Modulus.two_three_mul_ne t1.2.1; have mt2 := Modulus.two_three_mul_ne t2.2.1; have mt3 := Modulus.two_three_mul_ne t3.2.1; grind)
          · exfalso
            simp only [Small, Mirror, HLine, VLine, NoDiff, XmS, XmX, XmY] at t0 t1 t2 t3
            first | grind | (have mt1 := Modulus.two_three_mul_ne t1.2.1; have mt2 := Modulus.two_three_mul_ne t2.2.1; have mt3 := Modulus.two_three_mul_ne t3.2.1; grind)
          · have a3 := small_axis t3 s3
            exact (cert16 τ e₄ t3 t1 t2).le (by decide) _ hL hall
        · exfalso
          simp only [Small, Mirror, HLine, VLine, NoDiff, XmS, XmX, XmY] at t0 t1 t2
          first | grind | (have mt1 := Modulus.two_three_mul_ne t1.2.1; have mt2 := Modulus.two_three_mul_ne t2.2.1; grind)
        · have a2 := small_axis t2 s2
          rcases fold_type (live_of_sol s3) with t3 | t3 | t3 | t3
          · exfalso
            simp only [Small, Mirror, HLine, VLine, NoDiff, XmS, XmX, XmY] at t0 t1 t2 t3 a2
            first | grind | (have mt1 := Modulus.two_three_mul_ne t1.2.1; grind)
          · exfalso
            simp only [Small, Mirror, HLine, VLine, NoDiff, XmS, XmX, XmY] at t0 t1 t2 t3 a2
            first | grind | (have mt1 := Modulus.two_three_mul_ne t1.2.1; have mt3 := Modulus.two_three_mul_ne t3.2.1; grind)
          · exact (cert15 τ e₄ t2 t1 t3).le (by decide) _ hL hall
          · have a3 := small_axis t3 s3
            exact (cert12 τ e₄ t2 t3).le (by decide) _ hL hall
      · rcases fold_type (live_of_sol s2) with t2 | t2 | t2 | t2
        · exfalso
          simp only [Small, Mirror, HLine, VLine, NoDiff, XmS, XmX, XmY] at t0 t1 t2
          first | grind | (have mt1 := Modulus.two_three_mul_ne t1.2.1; grind)
        · exfalso
          simp only [Small, Mirror, HLine, VLine, NoDiff, XmS, XmX, XmY] at t0 t1 t2
          first | grind | (have mt1 := Modulus.two_three_mul_ne t1.2.1; have mt2 := Modulus.two_three_mul_ne t2.2.1; grind)
        · rcases fold_type (live_of_sol s3) with t3 | t3 | t3 | t3
          · exfalso
            simp only [Small, Mirror, HLine, VLine, NoDiff, XmS, XmX, XmY] at t0 t1 t2 t3
            first | grind | (have mt1 := Modulus.two_three_mul_ne t1.2.1; have mt2 := Modulus.two_three_mul_ne t2.2.1; grind)
          · exfalso
            simp only [Small, Mirror, HLine, VLine, NoDiff, XmS, XmX, XmY] at t0 t1 t2 t3
            first | grind | (have mt1 := Modulus.two_three_mul_ne t1.2.1; have mt2 := Modulus.two_three_mul_ne t2.2.1; have mt3 := Modulus.two_three_mul_ne t3.2.1; grind)
          · rcases xm_type τ e₄ hact with tx | tx | tx
            · exact (cert20 τ e₄ t1 t2 t3 tx).le (by decide) _ hL hall
            · exfalso
              simp only [Small, Mirror, HLine, VLine, NoDiff, XmS, XmX, XmY] at t0 t1 t2 t3 tx
              first | grind | (have mt1 := Modulus.two_three_mul_ne t1.2.1; have mt2 := Modulus.two_three_mul_ne t2.2.1; have mt3 := Modulus.two_three_mul_ne t3.2.1; have mtx := Modulus.two_three_mul_ne tx.2.1; grind)
            · exfalso
              simp only [Small, Mirror, HLine, VLine, NoDiff, XmS, XmX, XmY] at t0 t1 t2 t3 tx
              first | grind | (have mt1 := Modulus.two_three_mul_ne t1.2.1; have mt2 := Modulus.two_three_mul_ne t2.2.1; have mt3 := Modulus.two_three_mul_ne t3.2.1; have mtx := Modulus.two_three_mul_ne tx.2.1; grind)
          · have a3 := small_axis t3 s3
            exact (cert18 τ e₄ t3 t1 t2).le (by decide) _ hL hall
        · have a2 := small_axis t2 s2
          rcases fold_type (live_of_sol s3) with t3 | t3 | t3 | t3
          · exfalso
            simp only [Small, Mirror, HLine, VLine, NoDiff, XmS, XmX, XmY] at t0 t1 t2 t3 a2
            first | grind | (have mt1 := Modulus.two_three_mul_ne t1.2.1; grind)
          · exact (cert17 τ e₄ t2 t3 t1).le (by decide) _ hL hall
          · exfalso
            simp only [Small, Mirror, HLine, VLine, NoDiff, XmS, XmX, XmY] at t0 t1 t2 t3 a2
            first | grind | (have mt1 := Modulus.two_three_mul_ne t1.2.1; have mt3 := Modulus.two_three_mul_ne t3.2.1; grind)
          · have a3 := small_axis t3 s3
            exact (cert12 τ e₄ t2 t3).le (by decide) _ hL hall
      · have a1 := small_axis t1 s1
        rcases fold_type (live_of_sol s2) with t2 | t2 | t2 | t2
        · rcases fold_type (live_of_sol s3) with t3 | t3 | t3 | t3
          · exfalso
            simp only [Small, Mirror, HLine, VLine, NoDiff, XmS, XmX, XmY] at t0 t1 t2 t3 a1
            grind
          · exfalso
            simp only [Small, Mirror, HLine, VLine, NoDiff, XmS, XmX, XmY] at t0 t1 t2 t3 a1
            first | grind | (have mt3 := Modulus.two_three_mul_ne t3.2.1; grind)
          · exfalso
            simp only [Small, Mirror, HLine, VLine, NoDiff, XmS, XmX, XmY] at t0 t1 t2 t3 a1
            first | grind | (have mt3 := Modulus.two_three_mul_ne t3.2.1; grind)
          · have a3 := small_axis t3 s3
            exact (cert1 τ e₄ t1 t3).le (by decide) _ hL hall
        · rcases fold_type (live_of_sol s3) with t3 | t3 | t3 | t3
          · exfalso
            simp only [Small, Mirror, HLine, VLine, NoDiff, XmS, XmX, XmY] at t0 t1 t2 t3 a1
            first | grind | (have mt2 := Modulus.two_three_mul_ne t2.2.1; grind)
          · exfalso
            simp only [Small, Mirror, HLine, VLine, NoDiff, XmS, XmX, XmY] at t0 t1 t2 t3 a1
            first | grind | (have mt2 := Modulus.two_three_mul_ne t2.2.1; have mt3 := Modulus.two_three_mul_ne t3.2.1; grind)
          · rcases xm_type τ e₄ hact with tx | tx | tx
            · exact (cert7 τ e₄ t1 t2 tx).le (by decide) _ hL hall
            · exfalso
              simp only [Small, Mirror, HLine, VLine, NoDiff, XmS, XmX, XmY] at t0 t1 t2 t3 tx a1
              first | grind | (have mt2 := Modulus.two_three_mul_ne t2.2.1; have mt3 := Modulus.two_three_mul_ne t3.2.1; have mtx := Modulus.two_three_mul_ne tx.2.1; grind)
            · exfalso
              simp only [Small, Mirror, HLine, VLine, NoDiff, XmS, XmX, XmY] at t0 t1 t2 t3 tx a1
              first | grind | (have mt2 := Modulus.two_three_mul_ne t2.2.1; have mt3 := Modulus.two_three_mul_ne t3.2.1; have mtx := Modulus.two_three_mul_ne tx.2.1; grind)
          · have a3 := small_axis t3 s3
            exact (cert5 τ e₄ t1 t3 t2).le (by decide) _ hL hall
        · rcases fold_type (live_of_sol s3) with t3 | t3 | t3 | t3
          · exfalso
            simp only [Small, Mirror, HLine, VLine, NoDiff, XmS, XmX, XmY] at t0 t1 t2 t3 a1
            first | grind | (have mt2 := Modulus.two_three_mul_ne t2.2.1; grind)
          · exact (cert11 τ e₄ t1 t3 t2).le (by decide) _ hL hall
          · exfalso
            simp only [Small, Mirror, HLine, VLine, NoDiff, XmS, XmX, XmY] at t0 t1 t2 t3 a1
            first | grind | (have mt2 := Modulus.two_three_mul_ne t2.2.1; have mt3 := Modulus.two_three_mul_ne t3.2.1; grind)
          · have a3 := small_axis t3 s3
            exact (cert8 τ e₄ t1 t3 t2).le (by decide) _ hL hall
        · have a2 := small_axis t2 s2
          exact (cert3 τ e₄ t1 t2).le (by decide) _ hL hall
    · rcases fold_type (live_of_sol s1) with t1 | t1 | t1 | t1
      · rcases fold_type (live_of_sol s2) with t2 | t2 | t2 | t2
        · exfalso
          simp only [Small, Mirror, HLine, VLine, NoDiff, XmS, XmX, XmY] at t0 t1 t2
          first | grind | (have mt0 := Modulus.two_three_mul_ne t0.2.1; grind)
        · rcases fold_type (live_of_sol s3) with t3 | t3 | t3 | t3
          · exfalso
            simp only [Small, Mirror, HLine, VLine, NoDiff, XmS, XmX, XmY] at t0 t1 t2 t3
            first | grind | (have mt0 := Modulus.two_three_mul_ne t0.2.1; have mt2 := Modulus.two_three_mul_ne t2.2.1; grind)
          · exfalso
            simp only [Small, Mirror, HLine, VLine, NoDiff, XmS, XmX, XmY] at t0 t1 t2 t3
            first | grind | (have mt0 := Modulus.two_three_mul_ne t0.2.1; have mt2 := Modulus.two_three_mul_ne t2.2.1; have mt3 := Modulus.two_three_mul_ne t3.2.1; grind)
          · exfalso
            simp only [Small, Mirror, HLine, VLine, NoDiff, XmS, XmX, XmY] at t0 t1 t2 t3
            first | grind | (have mt0 := Modulus.two_three_mul_ne t0.2.1; have mt2 := Modulus.two_three_mul_ne t2.2.1; have mt3 := Modulus.two_three_mul_ne t3.2.1; grind)
          · have a3 := small_axis t3 s3
            rcases xm_type τ e₄ hact with tx | tx | tx
            · exact (cert4 τ e₄ t3 t2 tx).le (by decide) _ hL hall
            · exfalso
              simp only [Small, Mirror, HLine, VLine, NoDiff, XmS, XmX, XmY] at t0 t1 t2 t3 tx a3
              first | grind | (have mt0 := Modulus.two_three_mul_ne t0.2.1; have mt2 := Modulus.two_three_mul_ne t2.2.1; have mtx := Modulus.two_three_mul_ne tx.2.1; grind)
            · exact (cert6 τ e₄ t3 t2 tx).le (by decide) _ hL hall
        · exfalso
          simp only [Small, Mirror, HLine, VLine, NoDiff, XmS, XmX, XmY] at t0 t1 t2
          first | grind | (have mt0 := Modulus.two_three_mul_ne t0.2.1; have mt2 := Modulus.two_three_mul_ne t2.2.1; grind)
        · have a2 := small_axis t2 s2
          rcases fold_type (live_of_sol s3) with t3 | t3 | t3 | t3
          · exfalso
            simp only [Small, Mirror, HLine, VLine, NoDiff, XmS, XmX, XmY] at t0 t1 t2 t3 a2
            first | grind | (have mt0 := Modulus.two_three_mul_ne t0.2.1; grind)
          · exfalso
            simp only [Small, Mirror, HLine, VLine, NoDiff, XmS, XmX, XmY] at t0 t1 t2 t3 a2
            first | grind | (have mt0 := Modulus.two_three_mul_ne t0.2.1; have mt3 := Modulus.two_three_mul_ne t3.2.1; grind)
          · exact (cert44 τ e₄ t2 t0 t3).le (by decide) _ hL hall
          · have a3 := small_axis t3 s3
            exact (cert12 τ e₄ t2 t3).le (by decide) _ hL hall
      · rcases fold_type (live_of_sol s2) with t2 | t2 | t2 | t2
        · rcases fold_type (live_of_sol s3) with t3 | t3 | t3 | t3
          · exfalso
            simp only [Small, Mirror, HLine, VLine, NoDiff, XmS, XmX, XmY] at t0 t1 t2 t3
            first | grind | (have mt0 := Modulus.two_three_mul_ne t0.2.1; have mt1 := Modulus.two_three_mul_ne t1.2.1; grind)
          · exfalso
            simp only [Small, Mirror, HLine, VLine, NoDiff, XmS, XmX, XmY] at t0 t1 t2 t3
            first | grind | (have mt0 := Modulus.two_three_mul_ne t0.2.1; have mt1 := Modulus.two_three_mul_ne t1.2.1; have mt3 := Modulus.two_three_mul_ne t3.2.1; grind)
          · exfalso
            simp only [Small, Mirror, HLine, VLine, NoDiff, XmS, XmX, XmY] at t0 t1 t2 t3
            first | grind | (have mt0 := Modulus.two_three_mul_ne t0.2.1; have mt1 := Modulus.two_three_mul_ne t1.2.1; have mt3 := Modulus.two_three_mul_ne t3.2.1; grind)
          · have a3 := small_axis t3 s3
            rcases xm_type τ e₄ hact with tx | tx | tx
            · exact (cert31 τ e₄ t3 t1 tx).le (by decide) _ hL hall
            · exfalso
              simp only [Small, Mirror, HLine, VLine, NoDiff, XmS, XmX, XmY] at t0 t1 t2 t3 tx a3
              first | grind | (have mt0 := Modulus.two_three_mul_ne t0.2.1; have mt1 := Modulus.two_three_mul_ne t1.2.1; have mtx := Modulus.two_three_mul_ne tx.2.1; grind)
            · exact (cert14 τ e₄ t3 t1 tx).le (by decide) _ hL hall
        · rcases fold_type (live_of_sol s3) with t3 | t3 | t3 | t3
          · exfalso
            simp only [Small, Mirror, HLine, VLine, NoDiff, XmS, XmX, XmY] at t0 t1 t2 t3
            first | grind | (have mt0 := Modulus.two_three_mul_ne t0.2.1; have mt1 := Modulus.two_three_mul_ne t1.2.1; have mt2 := Modulus.two_three_mul_ne t2.2.1; grind)
          · exfalso
            simp only [Small, Mirror, HLine, VLine, NoDiff, XmS, XmX, XmY] at t0 t1 t2 t3
            first | grind | (have mt0 := Modulus.two_three_mul_ne t0.2.1; have mt1 := Modulus.two_three_mul_ne t1.2.1; have mt2 := Modulus.two_three_mul_ne t2.2.1; have mt3 := Modulus.two_three_mul_ne t3.2.1; grind)
          · exfalso
            simp only [Small, Mirror, HLine, VLine, NoDiff, XmS, XmX, XmY] at t0 t1 t2 t3
            first | grind | (have mt0 := Modulus.two_three_mul_ne t0.2.1; have mt1 := Modulus.two_three_mul_ne t1.2.1; have mt2 := Modulus.two_three_mul_ne t2.2.1; have mt3 := Modulus.two_three_mul_ne t3.2.1; grind)
          · have a3 := small_axis t3 s3
            exact (cert16 τ e₄ t3 t1 t2).le (by decide) _ hL hall
        · exfalso
          simp only [Small, Mirror, HLine, VLine, NoDiff, XmS, XmX, XmY] at t0 t1 t2
          first | grind | (have mt0 := Modulus.two_three_mul_ne t0.2.1; have mt1 := Modulus.two_three_mul_ne t1.2.1; have mt2 := Modulus.two_three_mul_ne t2.2.1; grind)
        · have a2 := small_axis t2 s2
          exact (cert50 τ e₄ t2 t0 t1).le (by decide) _ hL hall
      · rcases fold_type (live_of_sol s2) with t2 | t2 | t2 | t2
        · exfalso
          simp only [Small, Mirror, HLine, VLine, NoDiff, XmS, XmX, XmY] at t0 t1 t2
          first | grind | (have mt0 := Modulus.two_three_mul_ne t0.2.1; have mt1 := Modulus.two_three_mul_ne t1.2.1; grind)
        · exfalso
          simp only [Small, Mirror, HLine, VLine, NoDiff, XmS, XmX, XmY] at t0 t1 t2
          first | grind | (have mt0 := Modulus.two_three_mul_ne t0.2.1; have mt1 := Modulus.two_three_mul_ne t1.2.1; have mt2 := Modulus.two_three_mul_ne t2.2.1; grind)
        · exfalso
          simp only [Small, Mirror, HLine, VLine, NoDiff, XmS, XmX, XmY] at t0 t1 t2
          first | grind | (have mt0 := Modulus.two_three_mul_ne t0.2.1; have mt1 := Modulus.two_three_mul_ne t1.2.1; have mt2 := Modulus.two_three_mul_ne t2.2.1; grind)
        · have a2 := small_axis t2 s2
          exact (cert51 τ e₄ t2 t0 t1).le (by decide) _ hL hall
      · have a1 := small_axis t1 s1
        rcases fold_type (live_of_sol s2) with t2 | t2 | t2 | t2
        · rcases fold_type (live_of_sol s3) with t3 | t3 | t3 | t3
          · exfalso
            simp only [Small, Mirror, HLine, VLine, NoDiff, XmS, XmX, XmY] at t0 t1 t2 t3 a1
            first | grind | (have mt0 := Modulus.two_three_mul_ne t0.2.1; grind)
          · exfalso
            simp only [Small, Mirror, HLine, VLine, NoDiff, XmS, XmX, XmY] at t0 t1 t2 t3 a1
            first | grind | (have mt0 := Modulus.two_three_mul_ne t0.2.1; have mt3 := Modulus.two_three_mul_ne t3.2.1; grind)
          · rcases xm_type τ e₄ hact with tx | tx | tx
            · exact (cert47 τ e₄ t1 t0 tx).le (by decide) _ hL hall
            · exfalso
              simp only [Small, Mirror, HLine, VLine, NoDiff, XmS, XmX, XmY] at t0 t1 t2 t3 tx a1
              first | grind | (have mt0 := Modulus.two_three_mul_ne t0.2.1; have mt3 := Modulus.two_three_mul_ne t3.2.1; have mtx := Modulus.two_three_mul_ne tx.2.1; grind)
            · exfalso
              simp only [Small, Mirror, HLine, VLine, NoDiff, XmS, XmX, XmY] at t0 t1 t2 t3 tx a1
              first | grind | (have mt0 := Modulus.two_three_mul_ne t0.2.1; have mt3 := Modulus.two_three_mul_ne t3.2.1; have mtx := Modulus.two_three_mul_ne tx.2.1; grind)
          · have a3 := small_axis t3 s3
            exact (cert45 τ e₄ t1 t3 t0).le (by decide) _ hL hall
        · rcases fold_type (live_of_sol s3) with t3 | t3 | t3 | t3
          · exfalso
            simp only [Small, Mirror, HLine, VLine, NoDiff, XmS, XmX, XmY] at t0 t1 t2 t3 a1
            first | grind | (have mt0 := Modulus.two_three_mul_ne t0.2.1; have mt2 := Modulus.two_three_mul_ne t2.2.1; grind)
          · exfalso
            simp only [Small, Mirror, HLine, VLine, NoDiff, XmS, XmX, XmY] at t0 t1 t2 t3 a1
            first | grind | (have mt0 := Modulus.two_three_mul_ne t0.2.1; have mt2 := Modulus.two_three_mul_ne t2.2.1; have mt3 := Modulus.two_three_mul_ne t3.2.1; grind)
          · rcases xm_type τ e₄ hact with tx | tx | tx
            · exact (cert7 τ e₄ t1 t2 tx).le (by decide) _ hL hall
            · exfalso
              simp only [Small, Mirror, HLine, VLine, NoDiff, XmS, XmX, XmY] at t0 t1 t2 t3 tx a1
              first | grind | (have mt0 := Modulus.two_three_mul_ne t0.2.1; have mt2 := Modulus.two_three_mul_ne t2.2.1; have mt3 := Modulus.two_three_mul_ne t3.2.1; have mtx := Modulus.two_three_mul_ne tx.2.1; grind)
            · exfalso
              simp only [Small, Mirror, HLine, VLine, NoDiff, XmS, XmX, XmY] at t0 t1 t2 t3 tx a1
              first | grind | (have mt0 := Modulus.two_three_mul_ne t0.2.1; have mt2 := Modulus.two_three_mul_ne t2.2.1; have mt3 := Modulus.two_three_mul_ne t3.2.1; have mtx := Modulus.two_three_mul_ne tx.2.1; grind)
          · have a3 := small_axis t3 s3
            exact (cert5 τ e₄ t1 t3 t2).le (by decide) _ hL hall
        · exact (cert49 τ e₄ t1 t0 t2).le (by decide) _ hL hall
        · have a2 := small_axis t2 s2
          exact (cert3 τ e₄ t1 t2).le (by decide) _ hL hall
    · rcases fold_type (live_of_sol s1) with t1 | t1 | t1 | t1
      · rcases fold_type (live_of_sol s2) with t2 | t2 | t2 | t2
        · exfalso
          simp only [Small, Mirror, HLine, VLine, NoDiff, XmS, XmX, XmY] at t0 t1 t2
          first | grind | (have mt0 := Modulus.two_three_mul_ne t0.2.1; grind)
        · exfalso
          simp only [Small, Mirror, HLine, VLine, NoDiff, XmS, XmX, XmY] at t0 t1 t2
          first | grind | (have mt0 := Modulus.two_three_mul_ne t0.2.1; have mt2 := Modulus.two_three_mul_ne t2.2.1; grind)
        · rcases fold_type (live_of_sol s3) with t3 | t3 | t3 | t3
          · exfalso
            simp only [Small, Mirror, HLine, VLine, NoDiff, XmS, XmX, XmY] at t0 t1 t2 t3
            first | grind | (have mt0 := Modulus.two_three_mul_ne t0.2.1; have mt2 := Modulus.two_three_mul_ne t2.2.1; grind)
          · exfalso
            simp only [Small, Mirror, HLine, VLine, NoDiff, XmS, XmX, XmY] at t0 t1 t2 t3
            first | grind | (have mt0 := Modulus.two_three_mul_ne t0.2.1; have mt2 := Modulus.two_three_mul_ne t2.2.1; have mt3 := Modulus.two_three_mul_ne t3.2.1; grind)
          · rcases xm_type τ e₄ hact with tx | tx | tx
            · exact (cert54 τ e₄ t0 t2 t3 tx).le (by decide) _ hL hall
            · exfalso
              simp only [Small, Mirror, HLine, VLine, NoDiff, XmS, XmX, XmY] at t0 t1 t2 t3 tx
              first | grind | (have mt0 := Modulus.two_three_mul_ne t0.2.1; have mt2 := Modulus.two_three_mul_ne t2.2.1; have mt3 := Modulus.two_three_mul_ne t3.2.1; have mtx := Modulus.two_three_mul_ne tx.2.1; grind)
            · exfalso
              simp only [Small, Mirror, HLine, VLine, NoDiff, XmS, XmX, XmY] at t0 t1 t2 t3 tx
              first | grind | (have mt0 := Modulus.two_three_mul_ne t0.2.1; have mt2 := Modulus.two_three_mul_ne t2.2.1; have mt3 := Modulus.two_three_mul_ne t3.2.1; have mtx := Modulus.two_three_mul_ne tx.2.1; grind)
          · have a3 := small_axis t3 s3
            exact (cert53 τ e₄ t3 t0 t2).le (by decide) _ hL hall
        · have a2 := small_axis t2 s2
          rcases fold_type (live_of_sol s3) with t3 | t3 | t3 | t3
          · exfalso
            simp only [Small, Mirror, HLine, VLine, NoDiff, XmS, XmX, XmY] at t0 t1 t2 t3 a2
            first | grind | (have mt0 := Modulus.two_three_mul_ne t0.2.1; grind)
          · rcases xm_type τ e₄ hact with tx | tx | tx
            · exact (cert23 τ e₄ t2 t3 tx).le (by decide) _ hL hall
            · exfalso
              simp only [Small, Mirror, HLine, VLine, NoDiff, XmS, XmX, XmY] at t0 t1 t2 t3 tx a2
              first | grind | (have mt0 := Modulus.two_three_mul_ne t0.2.1; have mt3 := Modulus.two_three_mul_ne t3.2.1; have mtx := Modulus.two_three_mul_ne tx.2.1; grind)
            · exact (cert52 τ e₄ t2 t3 t0 tx (by simp only [Small, Mirror, HLine, VLine, NoDiff, XmS, XmX, XmY] at *; grind)).le (by decide) _ hL hall
          · exfalso
            simp only [Small, Mirror, HLine, VLine, NoDiff, XmS, XmX, XmY] at t0 t1 t2 t3 a2
            first | grind | (have mt0 := Modulus.two_three_mul_ne t0.2.1; have mt3 := Modulus.two_three_mul_ne t3.2.1; grind)
          · have a3 := small_axis t3 s3
            exact (cert12 τ e₄ t2 t3).le (by decide) _ hL hall
      · rcases fold_type (live_of_sol s2) with t2 | t2 | t2 | t2
        · exfalso
          simp only [Small, Mirror, HLine, VLine, NoDiff, XmS, XmX, XmY] at t0 t1 t2
          first | grind | (have mt0 := Modulus.two_three_mul_ne t0.2.1; have mt1 := Modulus.two_three_mul_ne t1.2.1; grind)
        · exfalso
          simp only [Small, Mirror, HLine, VLine, NoDiff, XmS, XmX, XmY] at t0 t1 t2
          first | grind | (have mt0 := Modulus.two_three_mul_ne t0.2.1; have mt1 := Modulus.two_three_mul_ne t1.2.1; have mt2 := Modulus.two_three_mul_ne t2.2.1; grind)
        · exfalso
          simp only [Small, Mirror, HLine, VLine, NoDiff, XmS, XmX, XmY] at t0 t1 t2
          first | grind | (have mt0 := Modulus.two_three_mul_ne t0.2.1; have mt1 := Modulus.two_three_mul_ne t1.2.1; have mt2 := Modulus.two_three_mul_ne t2.2.1; grind)
        · have a2 := small_axis t2 s2
          rcases fold_type (live_of_sol s3) with t3 | t3 | t3 | t3
          · rcases xm_type τ e₄ hact with tx | tx | tx
            · exact (cert32 τ e₄ t2 t1 tx).le (by decide) _ hL hall
            · exfalso
              simp only [Small, Mirror, HLine, VLine, NoDiff, XmS, XmX, XmY] at t0 t1 t2 t3 tx a2
              first | grind | (have mt0 := Modulus.two_three_mul_ne t0.2.1; have mt1 := Modulus.two_three_mul_ne t1.2.1; have mtx := Modulus.two_three_mul_ne tx.2.1; grind)
            · exact (cert58 τ e₄ t2 t1 t0 tx (by simp only [Small, Mirror, HLine, VLine, NoDiff, XmS, XmX, XmY] at *; grind)).le (by decide) _ hL hall
          · rcases xm_type τ e₄ hact with tx | tx | tx
            · exact (cert34 τ e₄ t1 t3 tx).le (by decide) _ hL hall
            · exfalso
              simp only [Small, Mirror, HLine, VLine, NoDiff, XmS, XmX, XmY] at t0 t1 t2 t3 tx a2
              first | grind | (have mt0 := Modulus.two_three_mul_ne t0.2.1; have mt1 := Modulus.two_three_mul_ne t1.2.1; have mt3 := Modulus.two_three_mul_ne t3.2.1; have mtx := Modulus.two_three_mul_ne tx.2.1; grind)
            · exact (cert59 τ e₄ t2 t1 t3 t0 tx (by simp only [Small, Mirror, HLine, VLine, NoDiff, XmS, XmX, XmY] at *; grind)).le (by decide) _ hL hall
          · exact (cert15 τ e₄ t2 t1 t3).le (by decide) _ hL hall
          · have a3 := small_axis t3 s3
            exact (cert12 τ e₄ t2 t3).le (by decide) _ hL hall
      · rcases fold_type (live_of_sol s2) with t2 | t2 | t2 | t2
        · rcases fold_type (live_of_sol s3) with t3 | t3 | t3 | t3
          · exfalso
            simp only [Small, Mirror, HLine, VLine, NoDiff, XmS, XmX, XmY] at t0 t1 t2 t3
            first | grind | (have mt0 := Modulus.two_three_mul_ne t0.2.1; have mt1 := Modulus.two_three_mul_ne t1.2.1; grind)
          · exfalso
            simp only [Small, Mirror, HLine, VLine, NoDiff, XmS, XmX, XmY] at t0 t1 t2 t3
            first | grind | (have mt0 := Modulus.two_three_mul_ne t0.2.1; have mt1 := Modulus.two_three_mul_ne t1.2.1; have mt3 := Modulus.two_three_mul_ne t3.2.1; grind)
          · rcases xm_type τ e₄ hact with tx | tx | tx
            · exact (cert62 τ e₄ t0 t1 t3 tx).le (by decide) _ hL hall
            · exfalso
              simp only [Small, Mirror, HLine, VLine, NoDiff, XmS, XmX, XmY] at t0 t1 t2 t3 tx
              first | grind | (have mt0 := Modulus.two_three_mul_ne t0.2.1; have mt1 := Modulus.two_three_mul_ne t1.2.1; have mt3 := Modulus.two_three_mul_ne t3.2.1; have mtx := Modulus.two_three_mul_ne tx.2.1; grind)
            · exfalso
              simp only [Small, Mirror, HLine, VLine, NoDiff, XmS, XmX, XmY] at t0 t1 t2 t3 tx
              first | grind | (have mt0 := Modulus.two_three_mul_ne t0.2.1; have mt1 := Modulus.two_three_mul_ne t1.2.1; have mt3 := Modulus.two_three_mul_ne t3.2.1; have mtx := Modulus.two_three_mul_ne tx.2.1; grind)
          · have a3 := small_axis t3 s3
            exact (cert61 τ e₄ t3 t0 t1).le (by decide) _ hL hall
        · exfalso
          simp only [Small, Mirror, HLine, VLine, NoDiff, XmS, XmX, XmY] at t0 t1 t2
          first | grind | (have mt0 := Modulus.two_three_mul_ne t0.2.1; have mt1 := Modulus.two_three_mul_ne t1.2.1; have mt2 := Modulus.two_three_mul_ne t2.2.1; grind)
        · rcases fold_type (live_of_sol s3) with t3 | t3 | t3 | t3
          · rcases xm_type τ e₄ hact with tx | tx | tx
            · exact (cert64 τ e₄ t0 t1 t2 tx).le (by decide) _ hL hall
            · exfalso
              simp only [Small, Mirror, HLine, VLine, NoDiff, XmS, XmX, XmY] at t0 t1 t2 t3 tx
              first | grind | (have mt0 := Modulus.two_three_mul_ne t0.2.1; have mt1 := Modulus.two_three_mul_ne t1.2.1; have mt2 := Modulus.two_three_mul_ne t2.2.1; have mtx := Modulus.two_three_mul_ne tx.2.1; grind)
            · exact (cert65 τ e₄ t0 t1 t2 tx).le (by decide) _ hL hall
          · exfalso
            simp only [Small, Mirror, HLine, VLine, NoDiff, XmS, XmX, XmY] at t0 t1 t2 t3
            first | grind | (have mt0 := Modulus.two_three_mul_ne t0.2.1; have mt1 := Modulus.two_three_mul_ne t1.2.1; have mt2 := Modulus.two_three_mul_ne t2.2.1; have mt3 := Modulus.two_three_mul_ne t3.2.1; grind)
          · exact (cert67 τ e₄ t0 t1 t2 t3).le (by decide) _ hL hall
          · have a3 := small_axis t3 s3
            exact (cert18 τ e₄ t3 t1 t2).le (by decide) _ hL hall
        · have a2 := small_axis t2 s2
          exact (cert63 τ e₄ t2 t0 t1).le (by decide) _ hL hall
      · have a1 := small_axis t1 s1
        rcases fold_type (live_of_sol s2) with t2 | t2 | t2 | t2
        · rcases fold_type (live_of_sol s3) with t3 | t3 | t3 | t3
          · exfalso
            simp only [Small, Mirror, HLine, VLine, NoDiff, XmS, XmX, XmY] at t0 t1 t2 t3 a1
            first | grind | (have mt0 := Modulus.two_three_mul_ne t0.2.1; grind)
          · exfalso
            simp only [Small, Mirror, HLine, VLine, NoDiff, XmS, XmX, XmY] at t0 t1 t2 t3 a1
            first | grind | (have mt0 := Modulus.two_three_mul_ne t0.2.1; have mt3 := Modulus.two_three_mul_ne t3.2.1; grind)
          · exfalso
            simp only [Small, Mirror, HLine, VLine, NoDiff, XmS, XmX, XmY] at t0 t1 t2 t3 a1
            first | grind | (have mt0 := Modulus.two_three_mul_ne t0.2.1; have mt3 := Modulus.two_three_mul_ne t3.2.1; grind)
          · have a3 := small_axis t3 s3
            exact (cert55 τ e₄ t1 t3 t0).le (by decide) _ hL hall
        · exact (cert57 τ e₄ t1 t2 t0).le (by decide) _ hL hall
        · rcases fold_type (live_of_sol s3) with t3 | t3 | t3 | t3
          · exfalso
            simp only [Small, Mirror, HLine, VLine, NoDiff, XmS, XmX, XmY] at t0 t1 t2 t3 a1
            first | grind | (have mt0 := Modulus.two_three_mul_ne t0.2.1; have mt2 := Modulus.two_three_mul_ne t2.2.1; grind)
          · exact (cert11 τ e₄ t1 t3 t2).le (by decide) _ hL hall
          · exfalso
            simp only [Small, Mirror, HLine, VLine, NoDiff, XmS, XmX, XmY] at t0 t1 t2 t3 a1
            first | grind | (have mt0 := Modulus.two_three_mul_ne t0.2.1; have mt2 := Modulus.two_three_mul_ne t2.2.1; have mt3 := Modulus.two_three_mul_ne t3.2.1; grind)
          · have a3 := small_axis t3 s3
            exact (cert8 τ e₄ t1 t3 t2).le (by decide) _ hL hall
        · have a2 := small_axis t2 s2
          exact (cert3 τ e₄ t1 t2).le (by decide) _ hL hall
    · have a0 := small_axis t0 s0
      rcases fold_type (live_of_sol s1) with t1 | t1 | t1 | t1
      · rcases fold_type (live_of_sol s2) with t2 | t2 | t2 | t2
        · exfalso
          simp only [Small, Mirror, HLine, VLine, NoDiff, XmS, XmX, XmY] at t0 t1 t2 a0
          grind
        · rcases fold_type (live_of_sol s3) with t3 | t3 | t3 | t3
          · exfalso
            simp only [Small, Mirror, HLine, VLine, NoDiff, XmS, XmX, XmY] at t0 t1 t2 t3 a0
            first | grind | (have mt2 := Modulus.two_three_mul_ne t2.2.1; grind)
          · exfalso
            simp only [Small, Mirror, HLine, VLine, NoDiff, XmS, XmX, XmY] at t0 t1 t2 t3 a0
            first | grind | (have mt2 := Modulus.two_three_mul_ne t2.2.1; have mt3 := Modulus.two_three_mul_ne t3.2.1; grind)
          · exfalso
            simp only [Small, Mirror, HLine, VLine, NoDiff, XmS, XmX, XmY] at t0 t1 t2 t3 a0
            first | grind | (have mt2 := Modulus.two_three_mul_ne t2.2.1; have mt3 := Modulus.two_three_mul_ne t3.2.1; grind)
          · have a3 := small_axis t3 s3
            rcases xm_type τ e₄ hact with tx | tx | tx
            · exact (cert4 τ e₄ t3 t2 tx).le (by decide) _ hL hall
            · exfalso
              simp only [Small, Mirror, HLine, VLine, NoDiff, XmS, XmX, XmY] at t0 t1 t2 t3 tx a0 a3
              first | grind | (have mt2 := Modulus.two_three_mul_ne t2.2.1; have mtx := Modulus.two_three_mul_ne tx.2.1; grind)
            · exact (cert6 τ e₄ t3 t2 tx).le (by decide) _ hL hall
        · rcases fold_type (live_of_sol s3) with t3 | t3 | t3 | t3
          · exfalso
            simp only [Small, Mirror, HLine, VLine, NoDiff, XmS, XmX, XmY] at t0 t1 t2 t3 a0
            first | grind | (have mt2 := Modulus.two_three_mul_ne t2.2.1; grind)
          · exfalso
            simp only [Small, Mirror, HLine, VLine, NoDiff, XmS, XmX, XmY] at t0 t1 t2 t3 a0
            first | grind | (have mt2 := Modulus.two_three_mul_ne t2.2.1; have mt3 := Modulus.two_three_mul_ne t3.2.1; grind)
          · rcases xm_type τ e₄ hact with tx | tx | tx
            · exact (cert28 τ e₄ t0 t2 t3 tx).le (by decide) _ hL hall
            · exfalso
              simp only [Small, Mirror, HLine, VLine, NoDiff, XmS, XmX, XmY] at t0 t1 t2 t3 tx a0
              first | grind | (have mt2 := Modulus.two_three_mul_ne t2.2.1; have mt3 := Modulus.two_three_mul_ne t3.2.1; have mtx := Modulus.two_three_mul_ne tx.2.1; grind)
            · exfalso
              simp only [Small, Mirror, HLine, VLine, NoDiff, XmS, XmX, XmY] at t0 t1 t2 t3 tx a0
              first | grind | (have mt2 := Modulus.two_three_mul_ne t2.2.1; have mt3 := Modulus.two_three_mul_ne t3.2.1; have mtx := Modulus.two_three_mul_ne tx.2.1; grind)
          · have a3 := small_axis t3 s3
            exact (cert27 τ e₄ t0 t3 t2).le (by decide) _ hL hall
        · have a2 := small_axis t2 s2
          exact (cert22 τ e₄ t0 t2).le (by decide) _ hL hall
      · rcases fold_type (live_of_sol s2) with t2 | t2 | t2 | t2
        · rcases fold_type (live_of_sol s3) with t3 | t3 | t3 | t3
          · exfalso
            simp only [Small, Mirror, HLine, VLine, NoDiff, XmS, XmX, XmY] at t0 t1 t2 t3 a0
            first | grind | (have mt1 := Modulus.two_three_mul_ne t1.2.1; grind)
          · exfalso
            simp only [Small, Mirror, HLine, VLine, NoDiff, XmS, XmX, XmY] at t0 t1 t2 t3 a0
            first | grind | (have mt1 := Modulus.two_three_mul_ne t1.2.1; have mt3 := Modulus.two_three_mul_ne t3.2.1; grind)
          · exfalso
            simp only [Small, Mirror, HLine, VLine, NoDiff, XmS, XmX, XmY] at t0 t1 t2 t3 a0
            first | grind | (have mt1 := Modulus.two_three_mul_ne t1.2.1; have mt3 := Modulus.two_three_mul_ne t3.2.1; grind)
          · have a3 := small_axis t3 s3
            rcases xm_type τ e₄ hact with tx | tx | tx
            · exact (cert31 τ e₄ t3 t1 tx).le (by decide) _ hL hall
            · exfalso
              simp only [Small, Mirror, HLine, VLine, NoDiff, XmS, XmX, XmY] at t0 t1 t2 t3 tx a0 a3
              first | grind | (have mt1 := Modulus.two_three_mul_ne t1.2.1; have mtx := Modulus.two_three_mul_ne tx.2.1; grind)
            · exact (cert14 τ e₄ t3 t1 tx).le (by decide) _ hL hall
        · exact (cert35 τ e₄ t0 t1 t2).le (by decide) _ hL hall
        · rcases fold_type (live_of_sol s3) with t3 | t3 | t3 | t3
          · exfalso
            simp only [Small, Mirror, HLine, VLine, NoDiff, XmS, XmX, XmY] at t0 t1 t2 t3 a0
            first | grind | (have mt1 := Modulus.two_three_mul_ne t1.2.1; have mt2 := Modulus.two_three_mul_ne t2.2.1; grind)
          · exfalso
            simp only [Small, Mirror, HLine, VLine, NoDiff, XmS, XmX, XmY] at t0 t1 t2 t3 a0
            first | grind | (have mt1 := Modulus.two_three_mul_ne t1.2.1; have mt2 := Modulus.two_three_mul_ne t2.2.1; have mt3 := Modulus.two_three_mul_ne t3.2.1; grind)
          · exfalso
            simp only [Small, Mirror, HLine, VLine, NoDiff, XmS, XmX, XmY] at t0 t1 t2 t3 a0
            first | grind | (have mt1 := Modulus.two_three_mul_ne t1.2.1; have mt2 := Modulus.two_three_mul_ne t2.2.1; have mt3 := Modulus.two_three_mul_ne t3.2.1; grind)
          · have a3 := small_axis t3 s3
            exact (cert36 τ e₄ t3 t1 t2).le (by decide) _ hL hall
        · have a2 := small_axis t2 s2
          exact (cert33 τ e₄ t0 t2 t1).le (by decide) _ hL hall
      · rcases fold_type (live_of_sol s2) with t2 | t2 | t2 | t2
        · rcases fold_type (live_of_sol s3) with t3 | t3 | t3 | t3
          · exfalso
            simp only [Small, Mirror, HLine, VLine, NoDiff, XmS, XmX, XmY] at t0 t1 t2 t3 a0
            first | grind | (have mt1 := Modulus.two_three_mul_ne t1.2.1; grind)
          · exfalso
            simp only [Small, Mirror, HLine, VLine, NoDiff, XmS, XmX, XmY] at t0 t1 t2 t3 a0
            first | grind | (have mt1 := Modulus.two_three_mul_ne t1.2.1; have mt3 := Modulus.two_three_mul_ne t3.2.1; grind)
          · exact (cert39 τ e₄ t0 t1 t3).le (by decide) _ hL hall
          · have a3 := small_axis t3 s3
            exact (cert37 τ e₄ t0 t3 t1).le (by decide) _ hL hall
        · exact (cert41 τ e₄ t0 t2 t1).le (by decide) _ hL hall
        · exact (cert42 τ e₄ t0 t1 t2).le (by decide) _ hL hall
        · have a2 := small_axis t2 s2
          exact (cert40 τ e₄ t0 t2 t1).le (by decide) _ hL hall
      · have a1 := small_axis t1 s1
        exact (cert29 τ e₄ t0 t1).le (by decide) _ hL hall

end MonsterHash.TheoremG

/-! ## Every two-round trail -/

namespace MonsterHash.TheoremG
open MonsterHash MonsterHash.Fold MonsterHash.Round MonsterHash.Shortcut MonsterHash.TwoRounds
  MonsterHash.RightPairs MonsterHash.CrossMix MonsterHash.ThroughXM

set_option linter.unusedSectionVars false

variable {p : Nat} [NeZero p] [Modulus p]
local notation "F" => Fin p

/-- `S` is a right pair of a two-round trail: the pair `(S, S + Δ)` enters round 1's
Feistel step with difference `τ₁.Δ`, follows `τ₁` there and shows `e₄` at round 1's
cross-mix fold, enters round 2's Feistel step with difference `τ₂.Δ`, follows `τ₂` and
shows `e₄'` at round 2's cross-mix fold.  The XORs are not constrained: a trail that also
fixes them has fewer pairs. -/
def TwoRoundTrail (K₁ K₂ : Key p) (Δ : St p) (τ₁ : Trail p) (e₄ : F × F) (τ₂ : Trail p) (e₄' : F × F)
    (S : St p) : Prop :=
  sl2Step K₁.M (add S Δ) = add (sl2Step K₁.M S) τ₁.Δ ∧
  FollowsXM τ₁ e₄ (sl2Step K₁.M S) ∧
  sl2Step K₂.M (round K₁ (add S Δ)) = add (sl2Step K₂.M (round K₁ S)) τ₂.Δ ∧
  FollowsXM τ₂ e₄' (sl2Step K₂.M (round K₁ S))

theorem xorFree_of_inactive {τ : Trail p} {e₄ : F × F} {V : St p} (h : FollowsXM τ e₄ V)
    (hx : τ.D₄.b = 0 ∧ τ.D₄.d = 0) : xorFree (feistel4 V) (feistel4 (add V τ.Δ)) := by
  obtain ⟨_, _, _, k4⟩ := h.1.chain
  rw [k4]
  simp only [xorFree, add, hx.1, hx.2]
  constructor <;> grind

/-- **Every two-round trail has at most 1536 right pairs** among the p⁴ states (p⁴ ≈ 2²⁴⁴
at p = 2^61 − 1), for any valid first key, any second key with a sound linear part and any
nonzero input difference.  If a round's cross-mix fold sees a
difference, Theorem G bounds that round alone (the SL(2) step and the round are
bijections); if neither does, Theorem E gives 36. -/
theorem two_round_bound (K₁ K₂ : Key p) (hK₁ : K₁.Valid) (hK₂ : K₂.Lin) (Δ : St p)
    (hΔ : Δ ≠ ⟨0, 0, 0, 0⟩) (τ₁ τ₂ : Trail p) (e₄ e₄' : F × F) :
    AtMost (TwoRoundTrail K₁ K₂ Δ τ₁ e₄ τ₂ e₄') 1536 := by
  by_cases h1 : τ₁.D₄.b = 0 ∧ τ₁.D₄.d = 0
  · by_cases h2 : τ₂.D₄.b = 0 ∧ τ₂.D₄.d = 0
    · -- neither cross-mix sees a difference: Theorem E
      have hE := two_round_right_pairs K₁ K₂ hK₁ hK₂ Δ τ₂.Δ hΔ τ₂.e₀ τ₂.e₁ τ₂.e₂ τ₂.e₃
      refine (hE.mono ?_).le (by decide)
      intro S ⟨a1, f1, a2, f2⟩
      refine ⟨?_, a2, f2.1, ?_⟩
      · rw [a1]; exact xorFree_of_inactive f1 h1
      · rw [a2]; exact xorFree_of_inactive f2 h2
    · -- round 2's cross-mix sees a difference: Theorem G on round 2
      exact AtMost.of_inj (fun S => sl2Step K₂.M (round K₁ S)) (through_crossmix τ₂ e₄' h2)
        (fun S hS => hS.2.2.2)
        (fun S S' _ _ e => round_injective hK₁ (sl2Step_inj _ (hK₂.det) e))
  · -- round 1's cross-mix sees a difference: Theorem G on round 1
    exact AtMost.of_inj (fun S => sl2Step K₁.M S) (through_crossmix τ₁ e₄ h1)
      (fun S hS => hS.2.1)
      (fun S S' _ _ e => sl2Step_inj _ (hK₁.det) e)

end MonsterHash.TheoremG
