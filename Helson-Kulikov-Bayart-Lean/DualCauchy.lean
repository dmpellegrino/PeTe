import EnergyCauchy
import DualTail
import SobolevTails

noncomputable section
namespace Helson
open MeasureTheory

theorem dual_cauchy {g : ℂ → ℝ} (cg : Continuous g) (hs : tsupport g ⊆ Metric.ball (0:ℂ) 1)
    (hg : ∀ z, 0 ≤ g z) {t : ℝ} (ht : 0 < t) (c : ℝ) (hc : 0 ≤ c) :
    dualTail g c t ≤ Real.sqrt (closedTail g t * (1+closedTail g t)) *
      Real.sqrt ((∫ z, g z ^ 2 * tauWeight z ∂diskArea) + c^2) := by
  let h := fun z => if t ≤ g z then tauWeight z else 0
  let f := fun z => g z ^ 2 * tauWeight z
  have htau (z : ℂ) : 0 ≤ tauWeight z := by unfold tauWeight; positivity
  have hh (z : ℂ) : 0 ≤ h z := by
    unfold h
    split
    · exact htau z
    · exact le_rfl
  have hf (z : ℂ) : 0 ≤ f z := mul_nonneg (sq_nonneg _) (htau z)
  have ih : Integrable h diskArea := (compact_tails cg hs ht).2
  have fi : Integrable f diskArea := compact_weighted cg hs (fun x => x^2) (by fun_prop) (by simp)
  have ig : Integrable (fun z => g z * h z) diskArea := by
    have he : Integrable (fun z => g z * tauWeight z) diskArea :=
      compact_weighted cg hs id continuous_id rfl
    apply (he.indicator (measurableSet_le measurable_const cg.measurable :
      MeasurableSet {z | t ≤ g z})).congr
    filter_upwards with z
    by_cases hz : t ≤ g z <;> simp [h,hz]
  let A := ∫ z, g z * h z ∂diskArea
  let T := closedTail g t
  let B := ∫ z, f z ∂diskArea
  have hA : 0 ≤ A := integral_nonneg fun z => mul_nonneg (hg z) (hh z)
  have hT : 0 ≤ T := closedTail_nonneg g t
  have hB : 0 ≤ B := integral_nonneg hf
  have hd : dualTail g c t = A + c*T := by
    change _ = (∫ z, g z * h z ∂diskArea) + c * ∫ z, h z ∂diskArea
    rw [← integral_const_mul, ← integral_add ig (ih.const_mul _)]
    apply integral_congr_ae
    filter_upwards with z
    by_cases hz : t ≤ g z <;> simp [h,hz,add_mul]
  have hsq : A^2 ≤ T * B := by
    have e (z : ℂ) : Real.sqrt (f z) * Real.sqrt (h z) = g z * h z := by
      rw [show f z = g z ^ 2 * tauWeight z by rfl, Real.sqrt_mul (sq_nonneg _),
        Real.sqrt_sq (hg z), mul_assoc]
      by_cases hz : t ≤ g z
      · simp only [h, if_pos hz, ← sq, Real.sq_sqrt (htau z)]
      · simp [h, hz]
    have hcs := disk_sqrt_cauchy hf hh fi ih
    simp_rw [e] at hcs
    exact hcs
  rw [hd]
  change A+c*T ≤ Real.sqrt (T*(1+T)) * Real.sqrt (B+c^2)
  rw [← Real.sqrt_mul (by positivity), Real.le_sqrt (by positivity) (by positivity)]
  linarith only [mul_nonneg (add_nonneg zero_le_one hT) (sub_nonneg.mpr hsq),
    mul_nonneg hT (sq_nonneg (A-c))]

#print axioms dual_cauchy
end Helson
