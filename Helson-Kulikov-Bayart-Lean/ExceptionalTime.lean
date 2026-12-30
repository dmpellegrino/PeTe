import ProjectedEnergy
noncomputable section
namespace Helson.ClockData
open MeasureTheory Real Set
open scoped Classical
variable {n : ℕ} {p : ℝ} (a : ClockData n p)

def badWeight (i : Fin (n+1)) (z : ℂ) :=
  if z ∈ a.exc i then ‖a.B i z‖^2 else 0

def badCost (i : Fin (n+1)) (z : ℂ) :=
  (radialDepth (phi (-a.w i) z) + log 4)*a.badWeight i z

theorem bad_eq (hp : 1 < p) (i : Fin (n+1)) (t : ℝ) :
    a.exceptionalMass i t = ∫ z, if a.onset i ≤ t ∧ t < a.depth z then a.badWeight i z
      else 0 ∂bergman p := by
  letI := bergman_probability hp
  by_cases ht : a.onset i ≤ t
  · rw [exceptionalMass,if_pos ht,lp_sq_integral]
    apply integral_congr_ae
    filter_upwards [mask_ae (a.bad_meas i t) (a.B i)] with z h
    rw [h]
    by_cases hz : t < a.depth z <;> by_cases he : z ∈ a.exc i <;>
      simp [ht,hz,he,badWeight,badSet,indicator]
  · simp [exceptionalMass,ht]

theorem exceptional_bound (hp : 1 < p) (hw : ∀ i, ‖a.w i‖ < 1)
    (i : Fin (n+1)) (hi : Integrable (a.badCost i) (bergman p)) :
    IntegrableOn (a.exceptionalMass i) (Ici a.start) ∧
    (∫ t in Ici a.start, a.exceptionalMass i t) ≤ 5 * ∫ z, a.badCost i z ∂bergman p := by
  letI := bergman_probability hp
  have mw : Measurable (a.badWeight i) :=
    Measurable.ite (a.exc_meas i) ((Lp.stronglyMeasurable (a.B i)).measurable.norm.pow_const 2)
      measurable_const
  have hn (z) : 0 ≤ a.badWeight i z := by unfold badWeight; split <;> positivity
  have hd : ∀ᵐ z ∂bergman p, ‖z‖ < 1 := by
    unfold bergman
    apply Filter.Eventually.filter_mono (withDensity_absolutelyContinuous _ _).ae_le
    rw [diskArea_open]
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with z hz
    rwa [Metric.mem_ball,dist_zero_right] at hz
  let F := fun z => max (a.depth z-a.onset i) 0 * a.badWeight i z
  have he : F ≤ᵐ[bergman p] (fun z => 5*a.badCost i z) := by
    filter_upwards [hd] with z hz
    have hx : ‖-a.w i‖ < 1 := by rw [norm_neg]; exact hw i
    have h := a.outer_length hw i (phi_open hx hz)
    have e := phi_left hx hz.le
    rw [neg_neg] at e
    rw [e] at h
    unfold F badCost
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right h (hn z)
  have mf : Measurable F :=
    ((a.depth_meas.sub measurable_const).max measurable_const).mul mw
  have hf : Integrable F (bergman p) := by
    apply (hi.const_mul 5).mono' mf.aestronglyMeasurable
    filter_upwards [he] with z h
    rw [Real.norm_of_nonneg (show 0 ≤ F z from mul_nonneg (le_max_right _ _) (hn z))]
    exact h
  have k := weighted_window (show a.start ≤ a.onset i from le_max_left _ _)
    a.depth_meas mw hn hf
  rw [funext (a.bad_eq hp i)]
  refine ⟨k.1,k.2.trans_le ?_⟩
  rw [← integral_const_mul]
  exact integral_mono_ae hf (hi.const_mul 5) he

#print axioms exceptional_bound
end Helson.ClockData
