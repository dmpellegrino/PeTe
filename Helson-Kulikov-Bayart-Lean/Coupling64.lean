import Compact64
noncomputable section
namespace Helson
open MeasureTheory Real MvPolynomial Set Metric
variable {n : ℕ} {p r : ℝ}

def gap64 (p : ℝ) (y : Fin n → ℂ) := p-1 + ∑ i, (1-‖y i‖^2)

theorem gap_integral64 (hp : 1 < p) (hm : (∫ z, ‖z‖^2 ∂bergman p) = p⁻¹) :
    Integrable (gap64 (n := n) p) (bergmanLaw n p) ∧
    (∫ y, gap64 p y ∂bergmanLaw n p) = p-1+n*(1-p⁻¹) := by
  letI := bergman_law_probability n hp
  have hi (i : Fin n) : Integrable (fun y : Fin n → ℂ => ‖y i‖^2) (bergmanLaw n p) :=
    joint_cont_integrable hp (by fun_prop)
  have he (i : Fin n) : (∫ y : Fin n → ℂ, ‖y i‖^2 ∂bergmanLaw n p) = p⁻¹ := by
    have h := bergman_coordinate hp i
    have e := integral_map h.measurable.aemeasurable
      (show AEStronglyMeasurable (fun z : ℂ => ‖z‖^2)
        (Measure.map (fun y => y i) (bergmanLaw n p)) from (by fun_prop : Continuous
          (fun z : ℂ => ‖z‖^2)).aestronglyMeasurable)
    rw [h.map_eq,hm] at e
    exact e.symm
  have ht (i : Fin n) : Integrable (fun y => 1-‖y i‖^2) (bergmanLaw n p) :=
    (integrable_const _).sub (hi i)
  have hs := integrable_finset_sum Finset.univ fun i _ => ht i
  refine ⟨(integrable_const _).add hs,?_⟩
  unfold gap64
  rw [integral_add (integrable_const _) hs,integral_finset_sum _ (fun i _ => ht i)]
  simp [integral_sub (integrable_const _) (hi _),he]
  ring

theorem gap_distance64 (hp : 1 < p) (y u : Fin n → ℂ)
    (hy : ∀ i, ‖y i‖ < 1) (hu : ∀ i, dist (y i) (u i) = 1-‖y i‖) :
    dist (p,y) ((1:ℝ),u) ≤ gap64 p y := by
  have h (i : Fin n) (_ : i ∈ Finset.univ) : 0 ≤ 1-‖y i‖^2 := by
    nlinarith [hy i,norm_nonneg (y i)]
  have hs := Finset.sum_nonneg h
  rw [Prod.dist_eq]
  unfold gap64
  apply max_le
  · rw [Real.dist_eq,abs_of_pos (sub_pos.mpr hp)]
    exact le_add_of_nonneg_right hs
  rw [dist_eq_norm,pi_norm_le_iff_of_nonneg (add_nonneg (sub_nonneg.mpr hp.le) hs)]
  intro i
  rw [Pi.sub_apply,← dist_eq_norm,hu]
  have e := Finset.single_le_sum h (Finset.mem_univ i)
  nlinarith [hy i,norm_nonneg (y i)]

#print axioms gap_integral64
end Helson
