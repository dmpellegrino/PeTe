import RosWeightedGaussTransferFinite
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
open Finset MeasureTheory
namespace RosWeighted
noncomputable section

variable {E : Type} [SeminormedAddCommGroup E] [MeasurableSpace E] [OpensMeasurableSpace E]

theorem continuous_truncatedNormPower (p H : ℝ) (hp : 0 ≤ p) :
    Continuous (truncatedNormPower p H : E → ℝ) := by
  unfold truncatedNormPower
  exact (Real.continuous_rpow_const hp).comp (continuous_norm.min continuous_const)

theorem integrable_truncatedNormPower (μ : Measure E) [IsFiniteMeasure μ] (p H : ℝ) (hp : 0 ≤ p)
    (hH : 0 ≤ H) : Integrable (truncatedNormPower p H) μ := by
  apply (integrable_const (H^p)).mono' (continuous_truncatedNormPower p H hp).aestronglyMeasurable
  filter_upwards [] with z
  rw [Real.norm_eq_abs,abs_of_nonneg (truncatedNormPower_nonneg p H hH z)]
  exact truncatedNormPower_upper p H hp hH z

theorem integral_radial_error (μ : Measure E) [IsProbabilityMeasure μ]
    (p H R ε : ℝ) (hp : 0 ≤ p) (hH : 0 ≤ H) (hR : 0 < R) (hε : 0 ≤ ε)
    (g : E → ℂ) (hg : Continuous g) (hBound : ∀ z, ‖g z‖ ≤ H^p+ε)
    (hLocal : ∀ z, ‖z‖ ≤ R → ‖g z-(truncatedNormPower p H z:ℂ)‖ ≤ ε)
    (V : ℝ) (hsq : Integrable (fun z : E => ‖z‖^2) μ)
    (hV : (∫ z, ‖z‖^2 ∂μ) ≤ V) :
    ‖(∫ z, g z ∂μ)-((∫ z, truncatedNormPower p H z ∂μ):ℝ)‖ ≤ ε+(2*H^p/R^2)*V := by
  have hgi : Integrable g μ := (integrable_const (H^p+ε)).mono' hg.aestronglyMeasurable
    (Filter.Eventually.of_forall hBound)
  have hfi : Integrable (fun z => (truncatedNormPower p H z:ℂ)) μ :=
    (integrable_truncatedNormPower μ p H hp hH).ofReal
  rw [← integral_complex_ofReal,← integral_sub hgi hfi]
  refine (norm_integral_le_integral_norm _).trans ?_
  calc
    _ ≤ ∫ z, (ε+(2*H^p/R^2)*‖z‖^2) ∂μ :=
      integral_mono (hgi.sub hfi).norm ((integrable_const ε).add (hsq.const_mul _))
        (fun z => radial_error_global p H R ε hp hH hR hε g hBound hLocal z)
    _ = ε+(2*H^p/R^2)*(∫ z, ‖z‖^2 ∂μ) := by
      rw [integral_add (integrable_const _) (hsq.const_mul _),integral_const_mul]
      simp [integral_const]
    _ ≤ _ := add_le_add_left (mul_le_mul_of_nonneg_left hV (by positivity)) _

theorem continuous_fourier_sum {T : Type} (L : T → E → ℝ) (hL : ∀ t, Continuous (L t))
    (S : Finset T) (b : T → ℂ) :
    Continuous (fun z => ∑ t ∈ S, b t*Complex.exp ((L t z:ℂ)*Complex.I)) := by
  apply continuous_finset_sum
  intro t ht
  exact continuous_const.mul (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp (hL t)).mul continuous_const))

theorem integral_fourier_sum {T : Type} (μ : Measure E) [IsFiniteMeasure μ]
    (L : T → E → ℝ) (hL : ∀ t, Continuous (L t)) (S : Finset T) (b : T → ℂ) :
    (∫ z, ∑ t ∈ S, b t*Complex.exp ((L t z:ℂ)*Complex.I) ∂μ) =
       ∑ t ∈ S, b t*(∫ z, Complex.exp ((L t z:ℂ)*Complex.I) ∂μ) := by
  have hi (t : T) : Integrable (fun z => Complex.exp ((L t z:ℂ)*Complex.I)) μ := by
    apply (integrable_const (1:ℝ)).mono'
    · exact (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp (hL t)).mul continuous_const)).aestronglyMeasurable
    · filter_upwards [] with z
      exact le_of_eq (Complex.norm_exp_ofReal_mul_I _)
  rw [integral_finset_sum S (fun t _ => (hi t).const_mul _)]
  simp_rw [integral_const_mul]

#print axioms integral_radial_error
#print axioms integral_fourier_sum
end
end RosWeighted
