import RosWeightedGaussTransferUniform
import Mathlib.Probability.Distributions.Gaussian
open Finset MeasureTheory ProbabilityTheory
namespace RosWeighted
noncomputable section

def rosGaussianReal (V : ℝ) : Measure ℝ := gaussianReal 0 V.toNNReal

instance rosGaussianReal_probability (V : ℝ) : IsProbabilityMeasure (rosGaussianReal V) := by
  unfold rosGaussianReal
  infer_instance

theorem rosGaussianReal_char (V t : ℝ) (hV : 0 ≤ V) :
    (∫ z, Complex.exp (((t*z:ℝ):ℂ)*Complex.I) ∂rosGaussianReal V) =
      (Real.exp (-t^2*V/2):ℂ) := by
  simp_rw [Complex.ofReal_mul]
  rw [← charFun_apply_real,rosGaussianReal,charFun_gaussianReal]
  rw [Complex.ofReal_exp]
  congr 1
  have hh : (V.toNNReal:ℝ) = V := Real.coe_toNNReal V hV
  push_cast
  rw [show (V.toNNReal:ℂ) = (V:ℂ) by exact_mod_cast hh]
  ring

theorem rosGaussianReal_mgf (V t : ℝ) (hV : 0 ≤ V) :
    (∫ z, Real.exp (t*z) ∂rosGaussianReal V) = Real.exp (V*t^2/2) := by
  have h := mgf_gaussianReal (p := rosGaussianReal V) (X := id) (μ := 0) (v := V.toNNReal)
    (by simp [rosGaussianReal]) t
  simpa [mgf,Real.coe_toNNReal V hV] using h

theorem rosGaussianReal_integrable_exp (V t : ℝ) (hV : 0 ≤ V) :
    Integrable (fun z => Real.exp (t*z)) (rosGaussianReal V) := by
  by_contra hfalse
  have h := rosGaussianReal_mgf V t hV
  rw [integral_undef hfalse] at h
  exact (Real.exp_ne_zero _ h.symm)

theorem square_le_exp_pair (x : ℝ) : x^2 ≤ 2*(Real.exp x + Real.exp (-x)) := by
  rcases le_total 0 x with h | h
  · nlinarith [Real.quadratic_le_exp_of_nonneg h,Real.exp_pos (-x)]
  · nlinarith [Real.quadratic_le_exp_of_nonneg (neg_nonneg.mpr h),Real.exp_pos x]

theorem rosGaussianReal_integrable_sq (V : ℝ) (hV : 0 ≤ V) :
    Integrable (fun z : ℝ => z^2) (rosGaussianReal V) := by
  have hpos : Integrable (fun z => Real.exp z) (rosGaussianReal V) := by
    simpa using rosGaussianReal_integrable_exp V 1 hV
  have hneg : Integrable (fun z => Real.exp (-z)) (rosGaussianReal V) := by
    simpa using rosGaussianReal_integrable_exp V (-1) hV
  exact ((hpos.add hneg).const_mul (2:ℝ)).mono' (by fun_prop)
    (Filter.Eventually.of_forall fun z => by simpa [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg z)] using square_le_exp_pair z)

theorem rosGaussianReal_sq_bound (V : ℝ) (hV : 0 ≤ V) (hV1 : V ≤ 1) :
    (∫ z, ‖z‖^2 ∂rosGaussianReal V) ≤ 4*Real.exp (1/2) := by
  simp_rw [Real.norm_eq_abs,sq_abs]
  have hpos : Integrable (fun z => Real.exp z) (rosGaussianReal V) := by
    simpa using rosGaussianReal_integrable_exp V 1 hV
  have hneg : Integrable (fun z => Real.exp (-z)) (rosGaussianReal V) := by
    simpa using rosGaussianReal_integrable_exp V (-1) hV
  calc
    _ ≤ ∫ z, 2*(Real.exp z + Real.exp (-z)) ∂rosGaussianReal V :=
      integral_mono (rosGaussianReal_integrable_sq V hV) ((hpos.add hneg).const_mul _) square_le_exp_pair
    _ = 4*Real.exp (V/2) := by
      rw [integral_const_mul,integral_add hpos hneg]
      have h1 := rosGaussianReal_mgf V 1 hV
      have h2 := rosGaussianReal_mgf V (-1) hV
      simp at h1 h2
      rw [h1,h2]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num)

theorem real_truncated_gaussian_uniform (p H δ : ℝ) (hp : 2 < p) (hH : 0 ≤ H) (hδ : 0 < δ) :
    ∃ c > 0, ∀ {I X : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
      [Nonempty X] (v : I → X → ℝ) (s : X) (V P : ℝ),
      V = (∑ i, finiteMean (fun x => (v i x)^2)) →
      P = (∑ i, finiteMean (fun x => |v i x|^p)) → V ≤ 1 → P ≤ c →
      |finiteMean (fun ω : RealPhaseSpace I X => truncatedNormPower p H (realPhaseRow v ω s)) -
        (∫ z, truncatedNormPower p H z ∂rosGaussianReal V)| ≤ δ :=
  real_truncated_uniform_measure p H δ (4*Real.exp (1/2)) hp hH hδ (by positivity)
    rosGaussianReal
    (fun V hV _ => by simpa [Real.norm_eq_abs,sq_abs] using rosGaussianReal_integrable_sq V hV)
    rosGaussianReal_sq_bound
    (fun V t hV _ => rosGaussianReal_char V t hV)

#print axioms rosGaussianReal_char
#print axioms rosGaussianReal_sq_bound
#print axioms real_truncated_gaussian_uniform
end
end RosWeighted
