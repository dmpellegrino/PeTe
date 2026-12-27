import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

namespace PTHeight
open scoped BigOperators RealInnerProductSpace

/-- Exact analytic statement of the certified interlacing theorem, isolated
as a proposition so that its consumers can be checked before joining imports. -/
def AnalyticStageContract (M d : ℕ) : Prop :=
  ∀ (J : ℕ) (a : Fin M → EuclideanSpace ℝ (Fin d)) (s : ℝ) (_ha : ∀ i, ‖a i‖ ≤ s)
    (_hM : 0 < M) (_hJ : 0 < J) (q R u ω : ℝ) (_hq : 2 ≤ q) (_hR : 1 ≤ R)
    (_hu : 0 < u) (_hus : u ≤ s) (_hs1 : s ≤ 1) (_hw : 0 < ω) (_hw1 : ω ≤ 1/2),
    let L := max 2 (s^2/(4*u))
    let T := 2^(2*J-1)*L
    let r := 8*q*(J:ℝ)
    let P := 40*(J:ℝ)*ω^(-2:ℝ)*T*R
    ∃ (I : Finset (Fin M)) (B : Fin M → Fin M → ℝ) (D : Fin M → EuclideanSpace ℝ (Fin d)),
      (1-ω)*(M:ℝ) ≤ (I.card:ℝ) ∧
      (∀ i j, B i j = B j i) ∧ (∀ i j, |B i j| ≤ s^2) ∧
      (∀ i, ‖D i‖ ≤ Real.sqrt 3*s/(J:ℝ)) ∧
      (∀ i ∈ I, (∑ j, |if j ∈ I then B i j else 0|^r) ≤ P^r) ∧
      ∀ y : EuclideanSpace ℝ (Fin d), ‖y‖ ≤ 1 → (∑ i, |⟪a i,y⟫|^q) ≤ R^q →
        ∃ (n : ℕ) (i : ℕ → Fin M) (c : ℕ → ℝ) (v : EuclideanSpace ℝ (Fin d)),
          (∀ k, i k ∈ I) ∧ (n:ℝ) ≤ s^2/u^2 ∧
          (∑ k ∈ Finset.range n, (c k)^2) ≤ 1/s^2 ∧
          (∑ k ∈ Finset.range n, |c k|) ≤ 1/u ∧ ‖v‖ ≤ 1 ∧
          (∑ j, |if j ∈ I then ⟪D j,v⟫ else 0|^(2*r)) ≤ (4*P/u)^(2*r) ∧
          ∀ j ∈ I, |⟪a j,y⟫-(∑ k ∈ Finset.range n, c k*B j (i k))-⟪D j,v⟫| ≤ 5*u/2

theorem stage_initial_radius_le (J ω R T e : ℝ) (hj : 1 ≤ J)
    (hw : 0 < ω) (hw1 : ω ≤ 1/2) (hR : 1 ≤ R) (ht : 1 ≤ T)
    (he : 0 < e) (he1 : e ≤ 1) :
    let P := 40*J*ω^(-2:ℝ)*T*R
    1 ≤ P ∧ 2*R+((8*J/ω)/R)*R ≤ P/e := by
  intro P
  have hr : 0 < R := by linarith
  have hj0 : 0 < J := by linarith
  have ht0 : 0 < T := by linarith
  have hb : 1 ≤ 8*J/ω := (le_div_iff₀ hw).2 (by linarith)
  have h : 2*R+8*J/ω ≤ P := by
    calc
      _ ≤ 3*(8*J/ω)*R := by
        nlinarith [mul_le_mul_of_nonneg_right hb hr.le,
          mul_le_mul_of_nonneg_left hR (by positivity : 0 ≤ 8*J/ω)]
      _ ≤ 5*(8*J/ω)*R*(T/ω) := by
        have h1 : 1 ≤ T/ω := (le_div_iff₀ hw).2 (by linarith)
        exact (show 3*(8*J/ω)*R ≤ 5*(8*J/ω)*R by gcongr; norm_num).trans
          (le_mul_of_one_le_right (by positivity) h1)
      _ = P := by
        unfold P
        rw [Real.rpow_neg hw.le,Real.rpow_two]
        field_simp
        ring
  have hp : 1 ≤ P := by linarith
  rw [div_mul_cancel₀ _ hr.ne']
  exact ⟨hp,h.trans ((le_div_iff₀ he).mpr (mul_le_of_le_one_right (by linarith) he1))⟩

#print axioms stage_initial_radius_le
end PTHeight

