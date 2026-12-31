import RosWeightedGaussTransferRealLaw
import Mathlib.MeasureTheory.Integral.Prod
open Finset MeasureTheory ProbabilityTheory
namespace RosWeighted
noncomputable section

def complexFromPair (z : ℝ×ℝ) : ℂ := (z.1:ℂ)+(z.2:ℂ)*Complex.I

theorem complexFromPair_cont : Continuous complexFromPair :=
  (Complex.continuous_ofReal.comp continuous_fst).add
    ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)

theorem complexFromPair_normSq (z : ℝ×ℝ) : ‖complexFromPair z‖^2 = z.1^2+z.2^2 := by
  rw [Complex.sq_norm,Complex.normSq_apply]
  simp [complexFromPair,Complex.mul_re,Complex.mul_im]
  ring

def rosGaussianComplex (V : ℝ) : Measure ℂ :=
  Measure.map complexFromPair ((rosGaussianReal (V/2)).prod (rosGaussianReal (V/2)))

instance rosGaussianComplex_probability (V : ℝ) : IsProbabilityMeasure (rosGaussianComplex V) :=
  isProbabilityMeasure_map complexFromPair_cont.measurable.aemeasurable

theorem rosGaussianComplex_char (V : ℝ) (t : ℂ) (hV : 0 ≤ V) :
    (∫ z, Complex.exp (((t*z).re:ℂ)*Complex.I) ∂rosGaussianComplex V) =
      (Real.exp (-‖t‖^2*V/4):ℂ) := by
  unfold rosGaussianComplex
  rw [integral_map (f := fun z : ℂ => Complex.exp (((t*z).re:ℂ)*Complex.I)) complexFromPair_cont.measurable.aemeasurable
    ((Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp (Complex.continuous_re.comp (continuous_const.mul continuous_id))).mul continuous_const)).aestronglyMeasurable : AEStronglyMeasurable (fun z => Complex.exp (((t*z).re:ℂ)*Complex.I)) _)]
  have he (z : ℝ×ℝ) : Complex.exp (((t*complexFromPair z).re:ℂ)*Complex.I) =
      Complex.exp (((t.re*z.1:ℝ):ℂ)*Complex.I)*Complex.exp ((((-t.im)*z.2:ℝ):ℂ)*Complex.I) := by
    have h : (t*complexFromPair z).re = t.re*z.1 + (-t.im)*z.2 := by
      simp [complexFromPair,Complex.mul_re,Complex.mul_im]
      ring
    rw [h,Complex.ofReal_add,add_mul,Complex.exp_add]
  simp_rw [he]
  rw [integral_prod_mul (fun x : ℝ => Complex.exp (((t.re*x:ℝ):ℂ)*Complex.I)) (fun y : ℝ => Complex.exp ((((-t.im)*y:ℝ):ℂ)*Complex.I)),rosGaussianReal_char (V/2) t.re (by linarith),
    rosGaussianReal_char (V/2) (-t.im) (by linarith),← Complex.ofReal_mul,← Real.exp_add]
  congr 2
  rw [Complex.sq_norm,Complex.normSq_apply]
  ring

theorem rosGaussianComplex_integrable_sq (V : ℝ) (hV : 0 ≤ V) :
    Integrable (fun z : ℂ => ‖z‖^2) (rosGaussianComplex V) := by
  unfold rosGaussianComplex
  rw [integrable_map_measure ((continuous_norm.pow 2).aestronglyMeasurable : AEStronglyMeasurable (fun z : ℂ => ‖z‖^2) _)
    complexFromPair_cont.measurable.aemeasurable]
  change Integrable (fun z : ℝ×ℝ => ‖complexFromPair z‖^2) _
  simp_rw [complexFromPair_normSq]
  have h := rosGaussianReal_integrable_sq (V/2) (by linarith)
  have hf := h.mul_prod (integrable_const (1:ℝ) (μ := rosGaussianReal (V/2)))
  have hg := (integrable_const (1:ℝ) (μ := rosGaussianReal (V/2))).mul_prod h
  simpa only [mul_one,one_mul] using hf.add hg

theorem rosGaussianComplex_sq_bound (V : ℝ) (hV : 0 ≤ V) (hV1 : V ≤ 1) :
    (∫ z, ‖z‖^2 ∂rosGaussianComplex V) ≤ 8*Real.exp (1/2) := by
  unfold rosGaussianComplex
  rw [integral_map complexFromPair_cont.measurable.aemeasurable
    ((continuous_norm.pow 2).aestronglyMeasurable : AEStronglyMeasurable (fun z : ℂ => ‖z‖^2) _)]
  simp_rw [complexFromPair_normSq]
  have h := rosGaussianReal_integrable_sq (V/2) (by linarith)
  have hf : Integrable (fun z : ℝ×ℝ => z.1^2) ((rosGaussianReal (V/2)).prod (rosGaussianReal (V/2))) := by
    simpa only [mul_one] using h.mul_prod (integrable_const (1:ℝ) (μ := rosGaussianReal (V/2)))
  have hg : Integrable (fun z : ℝ×ℝ => z.2^2) ((rosGaussianReal (V/2)).prod (rosGaussianReal (V/2))) := by
    simpa only [one_mul] using (integrable_const (1:ℝ) (μ := rosGaussianReal (V/2))).mul_prod h
  rw [integral_add hf hg,integral_fun_fst (fun z : ℝ => z^2),integral_fun_snd (fun z : ℝ => z^2)]
  simp
  have hbound := rosGaussianReal_sq_bound (V/2) (by linarith) (by linarith)
  simp_rw [Real.norm_eq_abs,sq_abs] at hbound
  linarith

theorem complex_truncated_gaussian_uniform (p H δ : ℝ) (hp : 2 < p) (hH : 0 ≤ H) (hδ : 0 < δ) :
    ∃ c > 0, ∀ {I X : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
      [Nonempty X] (v : I → X → ℂ) (s : X) (V P : ℝ),
      V = (∑ i, finiteMean (fun x => ‖v i x‖^2)) →
      P = (∑ i, finiteMean (fun x => ‖v i x‖^p)) → V ≤ 1 → P ≤ c →
      |finiteMean (fun ω : PhaseSpace I X => truncatedNormPower p H (phaseRow v ω s)) -
        (∫ z, truncatedNormPower p H z ∂rosGaussianComplex V)| ≤ δ :=
  complex_truncated_uniform_measure p H δ (8*Real.exp (1/2)) hp hH hδ (by positivity)
    rosGaussianComplex (fun V hV _ => rosGaussianComplex_integrable_sq V hV)
    rosGaussianComplex_sq_bound (fun V t hV _ => rosGaussianComplex_char V t hV)

#print axioms rosGaussianComplex_char
#print axioms rosGaussianComplex_sq_bound
#print axioms complex_truncated_gaussian_uniform
end
end RosWeighted
