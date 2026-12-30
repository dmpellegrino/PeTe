import OuterLength
noncomputable section
namespace Helson.ClockData
open MeasureTheory Real Set
open scoped Classical
variable {n : ℕ} {p : ℝ} (a : ClockData n p)

def remainderCost (hp : 1 < p) (G : DiskHilbert (n+1) p) (i : Fin (n+1))
    (y : Fin (n+1) → ℂ) :=
  (radialDepth (phi (-a.w i) (y i)) + log 4) * a.weight hp G i y

theorem window_bound (hp : 1 < p) (hw : ∀ i, ‖a.w i‖ < 1)
    (G : DiskHilbert (n+1) p) (i : Fin (n+1))
    (hi : Integrable (a.remainderCost hp G i) (bergmanLaw (n+1) p)) :
    Integrable (a.window hp G i) (bergmanLaw (n+1) p) ∧
      (∫ y, a.window hp G i y ∂bergmanLaw (n+1) p) ≤
        5 * ∫ y, a.remainderCost hp G i y ∂bergmanLaw (n+1) p := by
  have mw : Measurable (a.weight hp G i) :=
    Measurable.ite ((a.exc_meas i).preimage (measurable_pi_apply i)) measurable_const
      ((Lp.stronglyMeasurable (a.residual hp G i)).measurable.norm.pow_const 2)
  have me : Measurable (a.window hp G i) :=
    (((a.depth_meas.comp (measurable_pi_apply i)).sub measurable_const).max measurable_const).mul mw
  have hw0 (y) : 0 ≤ a.weight hp G i y := by unfold weight; split <;> positivity
  have h : a.window hp G i ≤ᵐ[bergmanLaw (n+1) p] fun y => 5 * a.remainderCost hp G i y := by
    filter_upwards [interior_ae (n+1) hp] with y hy
    have hx : ‖-a.w i‖ < 1 := by rw [norm_neg]; exact hw i
    have he := a.outer_length hw i (phi_open hx (hy i))
    have he' := phi_left hx (hy i).le
    rw [neg_neg] at he'
    rw [he'] at he
    unfold window remainderCost
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right he (hw0 y)
  have iw : Integrable (a.window hp G i) (bergmanLaw (n+1) p) := by
    apply (hi.const_mul 5).mono' me.aestronglyMeasurable
    filter_upwards [h] with y hy
    rw [Real.norm_of_nonneg (show 0 ≤ a.window hp G i y from
      mul_nonneg (le_max_right _ _) (hw0 y))]
    exact hy
  refine ⟨iw,?_⟩
  rw [← integral_const_mul]
  exact integral_mono_ae iw (hi.const_mul 5) h

theorem total_loss_bound (hp : 1 < p) (hw : ∀ i, ‖a.w i‖ < 1)
    (G : DiskHilbert (n+1) p)
    (hi : ∀ i, Integrable (a.remainderCost hp G i) (bergmanLaw (n+1) p)) :
    (∑ i, ∫ t in Ici a.start, 2 * a.loss hp G i t) ≤
      10 * ∑ i, ∫ y, a.remainderCost hp G i y ∂bergmanLaw (n+1) p := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  obtain ⟨iw,he⟩ := a.window_bound hp hw G i (hi i)
  rw [integral_const_mul,(a.loss_integral hp G i iw).2]
  linarith

#print axioms total_loss_bound
end Helson.ClockData
