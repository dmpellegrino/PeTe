import Ratios
import Mathlib.Probability.Distributions.Gaussian.CharFun
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

namespace TypicalBH.Radial
open MeasureTheory ProbabilityTheory Complex
open scoped Real RealInnerProductSpace
noncomputable section
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
set_option backward.isDefEq.respectTransparency false
lemma gaussCF (t : V) :
    charFun (gaussian V) t = Complex.exp (- (‖t‖ : ℂ)^2 / 4) := by
  rw [charFun_apply, gaussian, law, integral_withDensity_eq_integral_toReal_smul
    (f := fun x : V => gaussianWeight (Module.finrank ℝ V) ‖x‖)
    ((measurable_weight _).comp measurable_norm)
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  let C : ℂ := ↑(π ^ ((Module.finrank ℝ V : ℝ) / 2))
  have hc : C ≠ 0 := ofReal_ne_zero.mpr (by positivity)
  have eq (x : V) :
      (gaussianWeight (Module.finrank ℝ V) ‖x‖).toReal • Complex.exp (↑⟪x,t⟫ * I) =
      Complex.exp (-(1:ℂ) * ↑‖x‖^2 + I * ↑⟪t,x⟫) / C := by
    rw [gaussianWeight, ENNReal.toReal_ofReal (by positivity), real_smul,
      ofReal_div, div_mul_eq_mul_div, ofReal_exp, ← Complex.exp_add,
      ofReal_neg, ofReal_pow, real_inner_comm, neg_mul, one_mul, mul_comm _ I]
  simp_rw [eq]
  rw [integral_div, GaussianFourier.integral_cexp_neg_mul_sq_norm_add
    (show 0 < (1:ℂ).re by simp) I t, div_one, I_sq, neg_mul, one_mul, mul_one]
  have cp : (π : ℂ) ^ ((Module.finrank ℝ V : ℂ) / 2) = C := by
    unfold C
    rw [Complex.ofReal_cpow Real.pi_pos.le]
    push_cast
    rfl
  rw [cp, mul_comm, mul_div_cancel_right₀ _ hc]

def halfInner (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] :
    V →L[ℝ] V →L[ℝ] ℝ := (1/2:ℝ) • innerSL ℝ
lemma halfPos : (halfInner V).toBilinForm.IsPosSemidef := by
  exact (LinearMap.BilinForm.isPosSemidef_iff.2 isPosSemidef_inner).smul
    (by norm_num : (0:ℝ) ≤ 1/2)
lemma gaussFormula (t : V) : charFun (gaussian V) t =
    Complex.exp (↑⟪t,(0:V)⟫ * I - ↑(halfInner V t t) / 2) := by
  rw [gaussCF]
  simp [halfInner, innerSL_apply_apply ℝ]
  <;> ring_nf
instance gaussianIsGaussian : IsGaussian (gaussian V) :=
  isGaussian_iff_gaussian_charFun.2 ⟨0, halfInner V, halfPos, gaussFormula⟩

lemma gaussianId : HasGaussianLaw id (gaussian V) := IsGaussian.hasGaussianLaw_id
lemma gaussianMean : (∫ x : V, x ∂gaussian V) = 0 :=
  (gaussian_charFun_congr 0 _ halfPos gaussFormula).1.symm
lemma gaussianCross (u v : V) :
    (∫ x : V, ⟪u,x⟫ * ⟪v,x⟫ ∂gaussian V) = ⟪u,v⟫ / 2 := by
  have h := covarianceBilin_apply (gaussianId (V := V)).memLp_two u v
  have hm : (∫ x, id x ∂gaussian V) = 0 := gaussianMean
  rw [hm, ← (gaussian_charFun_congr 0 _ halfPos gaussFormula).2] at h
  simp only [sub_zero] at h
  rw [← h]
  simp [halfInner, innerSL_apply_apply ℝ]
  <;> ring
#print axioms gaussianId
#print axioms gaussianMean
#print axioms gaussianCross
end
end TypicalBH.Radial

