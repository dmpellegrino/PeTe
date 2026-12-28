import RosWeightedGaussTransferMoment
open Finset MeasureTheory ProbabilityTheory
namespace RosWeighted
noncomputable section

theorem rosGaussianReal_scale (c V : ℝ) (hV : 0 ≤ V) :
    Measure.map (fun z : ℝ => c*z) (rosGaussianReal V) = rosGaussianReal (c^2*V) := by
  unfold rosGaussianReal
  rw [gaussianReal_map_const_mul,mul_zero]
  congr 1
  apply NNReal.eq
  simp [Real.coe_toNNReal V hV,Real.coe_toNNReal (c^2*V) (by positivity)]

theorem rosGaussianComplex_scale (c V : ℝ) (hV : 0 ≤ V) :
    Measure.map (fun z : ℂ => (c:ℂ)*z) (rosGaussianComplex V) = rosGaussianComplex (c^2*V) := by
  unfold rosGaussianComplex
  have hmR : Measurable (fun z : ℝ => c*z) := measurable_const.mul measurable_id
  have hmC : Measurable (fun z : ℂ => (c:ℂ)*z) := measurable_const.mul measurable_id
  have h : rosGaussianReal (c^2*V/2) = Measure.map (fun z : ℝ => c*z) (rosGaussianReal (V/2)) := by
    rw [rosGaussianReal_scale c (V/2) (by linarith)]
    congr 1
    ring
  rw [h,Measure.map_prod_map _ _ hmR hmR,
    Measure.map_map hmC complexFromPair_cont.measurable,
    Measure.map_map complexFromPair_cont.measurable (hmR.prodMap hmR)]
  congr 1
  funext z
  simp [Function.comp,complexFromPair]
  push_cast
  ring

def rosGaussianRealBeta (p : ℝ) : ℝ := ∫ z, ‖z‖^p ∂rosGaussianReal 1

def rosGaussianComplexBeta (p : ℝ) : ℝ := ∫ z, ‖z‖^p ∂rosGaussianComplex 1

theorem rosGaussianReal_moment (p V : ℝ) (hp : 0 ≤ p) (hV : 0 ≤ V) :
    (∫ z, ‖z‖^p ∂rosGaussianReal V) = rosGaussianRealBeta p*V^(p/2) := by
  have h := rosGaussianReal_scale (Real.sqrt V) 1 (by norm_num)
  rw [Real.sq_sqrt hV,mul_one] at h
  rw [← h,integral_map (φ := fun z : ℝ => Real.sqrt V*z) (f := fun z : ℝ => ‖z‖^p)
    (measurable_const.mul measurable_id).aemeasurable (((Real.continuous_rpow_const hp).comp continuous_norm).aestronglyMeasurable)]
  simp_rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg V),Real.mul_rpow (Real.sqrt_nonneg V) (abs_nonneg _)]
  rw [integral_const_mul,Real.sqrt_eq_rpow,← Real.rpow_mul hV,show (1/2:ℝ)*p=p/2 by ring]
  unfold rosGaussianRealBeta
  simp_rw [Real.norm_eq_abs]
  ring

theorem rosGaussianComplex_moment (p V : ℝ) (hp : 0 ≤ p) (hV : 0 ≤ V) :
    (∫ z, ‖z‖^p ∂rosGaussianComplex V) = rosGaussianComplexBeta p*V^(p/2) := by
  have h := rosGaussianComplex_scale (Real.sqrt V) 1 (by norm_num)
  rw [Real.sq_sqrt hV,mul_one] at h
  rw [← h,integral_map (φ := fun z : ℂ => (Real.sqrt V:ℂ)*z) (f := fun z : ℂ => ‖z‖^p)
    (measurable_const.mul measurable_id).aemeasurable (((Real.continuous_rpow_const hp).comp continuous_norm).aestronglyMeasurable)]
  simp_rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg V),
    Real.mul_rpow (Real.sqrt_nonneg V) (norm_nonneg _)]
  rw [integral_const_mul,Real.sqrt_eq_rpow,← Real.rpow_mul hV,show (1/2:ℝ)*p=p/2 by ring]
  unfold rosGaussianComplexBeta
  ring

#print axioms rosGaussianReal_scale
#print axioms rosGaussianComplex_scale
#print axioms rosGaussianReal_moment
#print axioms rosGaussianComplex_moment
end
end RosWeighted
