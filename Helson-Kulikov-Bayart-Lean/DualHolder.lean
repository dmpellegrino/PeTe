import Means

noncomputable section
namespace Helson
open MeasureTheory
open scoped ComplexConjugate

theorem dual_holder {X : Type*} [MeasurableSpace X] {μ : Measure X} {κ : ℝ}
    (hk : 1 < κ) (F G : X → ℂ) (mf : Measurable F) (mg : Measurable G)
    (nf : ∫ x, ‖F x‖^κ ∂μ = 1) (ig : Integrable (fun x => ‖G x‖^κ) μ) :
    ‖∫ x, conj (((‖F x‖^(κ-2) : ℝ) : ℂ) * F x) * G x ∂μ‖ ≤ (∫ x, ‖G x‖^κ ∂μ)^(1/κ) := by
  let D := fun x => conj (((‖F x‖^(κ-2) : ℝ) : ℂ) * F x)
  have md : Measurable D := by
    unfold D
    apply Complex.continuous_conj.measurable.comp
    fun_prop
  have hc := Real.HolderConjugate.conjExponent hk
  have he (x : X) : ‖D x‖ ^ Real.conjExponent κ = ‖F x‖ ^ κ := by
    unfold D
    rw [RCLike.norm_conj, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
      ← Real.rpow_add_one' (norm_nonneg _) (by linarith : κ-2+1 ≠ 0),
      show κ-2+1 = κ-1 by ring, ← Real.rpow_mul (norm_nonneg _), hc.sub_one_mul_conj]
  have hd : MemLp D (ENNReal.ofReal (Real.conjExponent κ)) μ := by
    rw [← integrable_norm_rpow_iff md.aestronglyMeasurable
      (ENNReal.ofReal_ne_zero_iff.mpr hc.symm.pos) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hc.symm.nonneg]
    simp_rw [he]
    apply Classical.byContradiction
    intro hh
    exact zero_ne_one ((integral_undef hh).symm.trans nf)
  have hg : MemLp G (ENNReal.ofReal κ) μ := by
    rw [← integrable_norm_rpow_iff mg.aestronglyMeasurable
      (ENNReal.ofReal_ne_zero_iff.mpr hc.pos) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hc.nonneg]
    exact ig
  have h := integral_mul_norm_le_Lp_mul_Lq hc.symm hd hg
  simp_rw [he, nf, Real.one_rpow, one_mul] at h
  refine (norm_integral_le_integral_norm _).trans ?_
  change (∫ x, ‖D x * G x‖ ∂μ) ≤ _
  simp_rw [norm_mul]
  exact h

#print axioms dual_holder
end Helson
