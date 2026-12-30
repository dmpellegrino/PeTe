import Affinity

noncomputable section
namespace Helson
open MeasureTheory Set
open scoped Real

theorem poisson_shift {s : ℝ} (hs : 0 < s) (f : ℝ → ℝ)
    (pf : Function.Periodic f (2*π)) (t : ℝ) :
    (∫ u, f (t+u) ∂angleMeasure s) =
      ∫ x in Icc (-π) π, f x * poissonDensity s (x-t) := by
  let F := fun x => f x * poissonDensity s (x-t)
  have hF : Function.Periodic F (2*π) := by
    intro x
    unfold F poissonDensity
    rw [pf x, show x+2*π-t = x-t+2*π by ring, Real.cos_add_two_pi]
  have h := hF.intervalIntegral_add_eq (t + -π) (-π)
  rw [show t + -π + 2*π = t + π by ring, show -π + 2*π = π by ring,
    ← intervalIntegral.integral_comp_add_left F t] at h
  have hπ : -π ≤ π := by linarith [Real.pi_pos]
  rw [angle_formula hs, integral_Icc_eq_integral_Ioc,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hπ,
    ← intervalIntegral.integral_of_le hπ]
  simpa only [F, add_sub_cancel_left] using h

theorem angle_ae_Icc (s : ℝ) : ∀ᵐ t ∂angleMeasure s, t ∈ Icc (-π) π := by
  unfold angleMeasure
  exact (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Icc)

theorem convolution_of_kernel {s : ℝ} (hs : 0 < s) (f : ℝ → ℝ) (cf : Continuous f)
    (pf : Function.Periodic f (2*π))
    (h : ∀ x, (∫ t, poissonDensity s (x-t) ∂angleMeasure s) = poissonDensity (s+s) x) :
    (∫ t, ∫ u, f (t+u) ∂angleMeasure s ∂angleMeasure s) = ∫ t, f t ∂angleMeasure (s+s) := by
  letI := angle_probability hs
  let J := Icc (-π) π
  let F := fun t x => f x * poissonDensity s (x-t)
  have cm : Continuous (Function.uncurry F) :=
    (cf.comp continuous_snd).mul ((poisson_cont hs).comp (continuous_snd.sub continuous_fst))
  obtain ⟨M,hM⟩ := ((isCompact_Icc (a := -π) (b := π)).prod
    (isCompact_Icc (a := -π) (b := π))).bddAbove_image cm.norm.continuousOn
  have hi : Integrable (Function.uncurry F) ((angleMeasure s).prod (volume.restrict J)) := by
    apply (integrable_const M).mono' cm.aestronglyMeasurable
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (angle_ae_Icc s),
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem
        (show MeasurableSet J from measurableSet_Icc))] with v ht hx
    exact hM ⟨v, ⟨ht,hx⟩, rfl⟩
  simp_rw [poisson_shift hs f pf]
  rw [angle_formula (add_pos hs hs)]
  refine (integral_integral_swap hi).trans (integral_congr_ae ?_)
  filter_upwards with x
  change (∫ t, f x * poissonDensity s (x-t) ∂angleMeasure s) = _
  rw [integral_const_mul, h]

#print axioms poisson_shift
#print axioms angle_ae_Icc
#print axioms convolution_of_kernel
end Helson
