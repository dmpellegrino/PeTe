import RosWeightedFiniteFourierComplex
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

open Finset
open scoped ENNReal Function

namespace RosWeighted
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem geometric_packing (S : Finset E) (R r : ℝ) (hR : 0 ≤ R) (hr : 0 < r)
    (hS : ∀ x ∈ S, ‖x‖ ≤ R)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → r ≤ ‖x-y‖) :
    (S.card : ℝ) ≤ (1+2*R/r) ^ Module.finrank ℝ E := by
  classical
  borelize E
  let μ : MeasureTheory.Measure E := MeasureTheory.Measure.addHaar
  let δ : ℝ := r/2
  let ρ : ℝ := R+δ
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  set A := ⋃ x ∈ S, Metric.ball x δ with hA
  have hdis : Set.Pairwise (S : Set E) (Disjoint on fun x => Metric.ball x δ) := by
    rintro x hx y hy hxy
    apply Metric.ball_disjoint_ball
    rw [dist_eq_norm]
    have h := hsep x hx y hy hxy
    dsimp [δ]
    linarith
  have hsub : A ⊆ Metric.ball (0:E) ρ := by
    refine Set.iUnion₂_subset fun x hx => ?_
    apply Metric.ball_subset_ball'
    rw [dist_zero_right]
    dsimp [ρ]
    linarith [hS x hx]
  have hI :
      (S.card : ℝ≥0∞)*ENNReal.ofReal (δ^Module.finrank ℝ E)*μ (Metric.ball 0 1) ≤
        ENNReal.ofReal (ρ^Module.finrank ℝ E)*μ (Metric.ball 0 1) := by
    calc
      _ = μ A := by
        rw [hA, MeasureTheory.measure_biUnion_finset hdis fun x _ => Metric.isOpen_ball.measurableSet]
        simp only [μ.addHaar_ball_of_pos _ hδ, Finset.sum_const, nsmul_eq_mul,mul_assoc]
      _ ≤ μ (Metric.ball 0 ρ) := MeasureTheory.measure_mono hsub
      _ = _ := μ.addHaar_ball_of_pos _ hρ
  have hJ : (S.card : ℝ≥0∞)*ENNReal.ofReal (δ^Module.finrank ℝ E) ≤
      ENNReal.ofReal (ρ^Module.finrank ℝ E) :=
    (ENNReal.mul_le_mul_right (Metric.measure_ball_pos μ _ zero_lt_one).ne'
      (MeasureTheory.measure_ball_lt_top (μ := μ)).ne).mp hI
  have hK := ENNReal.toReal_le_of_le_ofReal (pow_nonneg hρ.le _) hJ
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (pow_nonneg hδ.le _)] at hK
  have hL := (le_div_iff₀ (pow_pos hδ _)).mpr hK
  rw [← div_pow] at hL
  convert hL using 2
  dsimp [δ,ρ]
  field_simp
  <;> ring

#print axioms geometric_packing
end
end RosWeighted
