import BoundedKernels
noncomputable section
namespace Helson
open MeasureTheory Real Set
open scoped Classical

theorem radial_time {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]
    (T : ℝ) {D w : X → ℝ}
    (md : Measurable D) (mw : Measurable w) (hw : ∀ x, 0 ≤ w x)
    (hi : Integrable (fun x => exp (-(max (D x) T)) * w x) μ) :
    let g := fun t => ∫ x, if D x ≤ t then exp (-t)*w x else 0 ∂μ
    IntegrableOn g (Ici T) ∧ (∫ t in Ici T, g t) = ∫ x, exp (-(max (D x) T)) * w x ∂μ := by
  let ν := (volume : Measure ℝ).restrict (Ici T)
  let f := fun x (t : ℝ) => if D x ≤ t then exp (-t)*w x else 0
  have hm : Measurable f.uncurry := by
    unfold Function.uncurry f
    exact Measurable.ite (measurableSet_le (md.comp measurable_fst) measurable_snd)
      (measurable_snd.neg.exp.mul (mw.comp measurable_fst)) measurable_const
  have e (x) : f x = (Ici (D x)).indicator (fun t => exp (-t)*w x) := by
    funext t
    simp [f,indicator]
  have er (x) : ν.restrict (Ici (D x)) = volume.restrict (Ioi (max (D x) T)) := by
    unfold ν
    rw [Measure.restrict_restrict measurableSet_Ici,Ici_inter_Ici]
    exact Measure.restrict_congr_set Ioi_ae_eq_Ici.symm
  have eq (x) : (∫ t, f x t ∂ν) = exp (-(max (D x) T))*w x := by
    rw [e,integral_indicator measurableSet_Ici,er,integral_mul_const,integral_exp_neg_Ioi]
  have hf : Integrable f.uncurry (μ.prod ν) := by
    apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
    constructor
    · filter_upwards with x
      change Integrable (f x) ν
      rw [e,integrable_indicator_iff measurableSet_Ici,IntegrableOn,er]
      exact (integrableOn_exp_neg_Ioi _).mul_const _
    · apply hi.congr
      filter_upwards with x
      change exp (-(max (D x) T)) * w x = ∫ t, ‖f x t‖ ∂ν
      rw [← eq]
      apply integral_congr_ae
      filter_upwards with t
      exact (Real.norm_of_nonneg (by unfold f; split; exact mul_nonneg (exp_pos _).le (hw x); exact le_rfl : 0 ≤ f x t)).symm
  refine ⟨hf.integral_prod_right,?_⟩
  change (∫ t, ∫ x, f x t ∂μ ∂ν) = _
  rw [← integral_integral_swap (f := f) hf]
  simp_rw [eq]


theorem radial_decay {H T : ℝ} (hH : 0 ≤ H) {z : ℂ} (hz : ‖z‖ < 1) :
    exp (-(max (clock H (radialDepth z)) T)) ≤ 1-‖z‖^2 := by
  have h : 0 ≤ radialDepth z := le_max_left _ _
  have h1 : radialDepth z ≤ clock H (radialDepth z) := by
    unfold clock
    linarith [log_nonneg (show 1 ≤ 1+radialDepth z by linarith)]
  refine (exp_le_exp.mpr (neg_le_neg (h1.trans (le_max_left _ T)))).trans_eq ?_
  rw [depth_formula hz,neg_neg,exp_log (by nlinarith [norm_nonneg z])]

#print axioms radial_time
#print axioms radial_decay
end Helson
