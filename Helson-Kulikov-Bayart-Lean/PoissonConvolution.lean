import PoissonAnalytic
import PoissonShift
import PoissonReproduce

noncomputable section
namespace Helson
open MeasureTheory Metric Set
open scoped Real

theorem poisson_kernel_convolution {s : ℝ} (hs : 0 < s) (u : ℝ) :
    (∫ t, poissonDensity s (u-t) ∂angleMeasure s) = poissonDensity (s+s) u := by
  letI := angle_probability hs
  have hd := poissonHol_diff hs u
  have hc : Continuous (fun t : ℝ => poissonHol s u (Complex.exp (t*Complex.I))) := by
    have h := hd.continuousOn
    rw [closure_ball _ one_ne_zero] at h
    refine h.comp_continuous (show Continuous (fun t : ℝ => Complex.exp (t*Complex.I))
      by fun_prop) ?_
    intro t
    simp [mem_closedBall]
  have hi : Integrable (fun t : ℝ => poissonHol s u (Complex.exp (t*Complex.I))) (angleMeasure s) := by
    obtain ⟨M,hM⟩ := (isCompact_Icc (a := -π) (b := π)).bddAbove_image hc.norm.continuousOn
    apply (integrable_const M).mono' hc.aestronglyMeasurable
    filter_upwards [angle_ae_Icc s] with t ht
    exact hM ⟨t, ht, rfl⟩
  apply mul_left_cancel₀ (by positivity : 2*π ≠ 0)
  rw [← integral_const_mul]
  simp_rw [← poissonHol_boundary s u]
  refine (Complex.reCLM.integral_comp_comm hi).trans ?_
  rw [poisson_reproduce hs _ hd]
  exact poissonHol_radial s u

theorem poisson_convolution {s : ℝ} (hs : 0 < s) (f : ℝ → ℝ) (cf : Continuous f)
    (pf : Function.Periodic f (2*π)) :
    (∫ t, ∫ u, f (t+u) ∂angleMeasure s ∂angleMeasure s) = ∫ t, f t ∂angleMeasure (s+s) :=
  convolution_of_kernel hs f cf pf (poisson_kernel_convolution hs)

#print axioms poisson_kernel_convolution
#print axioms poisson_convolution
end Helson
