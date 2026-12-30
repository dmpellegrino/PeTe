import DualTail

noncomputable section
namespace Helson
open MeasureTheory Set

theorem dual_layer {g : ℂ → ℝ} (cg : Continuous g) (hs : tsupport g ⊆ Metric.ball (0:ℂ) 1)
    (hg : ∀ z, 0 ≤ g z) {R : ℝ} (_hr : 0 < R) (hb : ∀ z, g z ≤ R) (c : ℝ) (hc : 0 ≤ c) :
    IntegrableOn (dualTail g c) (Ioc 0 R) volume ∧
    (∫ t in Ioc 0 R, dualTail g c t) =
      (∫ z, g z ^ 2 * tauWeight z ∂diskArea) + c * (∫ z, g z * tauWeight z ∂diskArea) := by
  letI : IsFiniteMeasure diskArea := isFiniteMeasure_restrict.mpr measure_closedBall_lt_top.ne
  let F := fun (z : ℂ) (t : ℝ) => if t ≤ g z then (g z+c)*tauWeight z else 0
  have hF (z : ℂ) : F z = (Iic (g z)).indicator (fun _ => (g z+c)*tauWeight z) := by
    ext t
    simp only [F, Set.indicator, mem_Iic]
  have hI (z : ℂ) : (∫ t in Ioc 0 R, F z t) =
      g z ^ 2 * tauWeight z + c * (g z * tauWeight z) := by
    rw [hF, setIntegral_indicator measurableSet_Iic, Ioc_inter_Iic, inf_eq_right.mpr (hb z),
      setIntegral_const, Real.volume_real_Ioc_of_le (hg z), sub_zero, smul_eq_mul]
    ring
  have i₂ : Integrable (fun z => g z ^ 2 * tauWeight z) diskArea :=
    compact_weighted cg hs (fun t => t^2) (by fun_prop) (by norm_num)
  have i₁ : Integrable (fun z => g z * tauWeight z) diskArea :=
    compact_weighted cg hs id continuous_id rfl
  have mF : Measurable (Function.uncurry F) := by
    exact Measurable.ite (measurableSet_le measurable_snd (cg.measurable.comp measurable_fst))
      (((cg.measurable.comp measurable_fst).add measurable_const).mul
        ((show Measurable tauWeight by unfold tauWeight; fun_prop).comp measurable_fst))
      measurable_const
  have iF : Integrable (Function.uncurry F) (diskArea.prod (volume.restrict (Ioc 0 R))) := by
    refine (integrable_prod_iff mF.aestronglyMeasurable).mpr ⟨?_, ?_⟩
    · filter_upwards with z
      change Integrable (F z) _
      rw [hF]
      exact (integrable_const _).indicator measurableSet_Iic
    apply (i₂.add (i₁.const_mul c)).congr
    filter_upwards with z
    refine (hI z).symm.trans (integral_congr_ae ?_)
    filter_upwards with t
    change F z t = ‖F z t‖
    rw [Real.norm_eq_abs, abs_of_nonneg]
    unfold F tauWeight
    have := hg z
    split <;> positivity
  refine ⟨iF.integral_prod_right, (integral_integral_swap iF).symm.trans ?_⟩
  simp_rw [hI]
  rw [integral_add i₂ (i₁.const_mul c), integral_const_mul]

#print axioms dual_layer
end Helson
