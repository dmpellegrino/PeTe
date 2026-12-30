import RotationSplit
noncomputable section
namespace Helson
open MeasureTheory Real Set

theorem large_angle {p κ X θ : ℝ} (hp : 1 < p) (hk : p ≤ κ) (hu : κ ≤ 2)
    (ht : ¬ Real.exp X * ‖(1:ℂ)-Complex.exp (θ*Complex.I)‖ < 1/32)
    {Z : ℂ → ℂ} (hi : Integrable (fun z => ‖Z z‖^2) (bergman p)) (S : Set ℂ) :
    (∫ z in S, ‖Z z-Z (turn θ z)‖^2 ∂bergman p) ≤
      4096 * fracGap κ (Real.exp X) θ * ∫ z, ‖Z z‖^2 ∂bergman p := by
  have hl : 1/1024 ≤ fracGap κ (exp X) θ := by
    refine le_min (by norm_num) ?_
    refine le_trans ?_ (Real.rpow_le_rpow (by norm_num) (le_of_not_gt ht) (by linarith))
    refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0:ℝ) < 1/32)
      (by norm_num) hu)
    rw [Real.rpow_two]
    norm_num
  let f := fun z => ‖Z z‖^2
  have m := turn_bergman p θ
  have hj : Integrable (fun z => f (turn θ z)) (bergman p) :=
    (m.integrable_comp hi.aestronglyMeasurable).mpr hi
  have he := integral_map m.measurable.aemeasurable
    (show AEStronglyMeasurable f ((bergman p).map (turn θ)) by
      rw [m.map_eq]; exact hi.aestronglyMeasurable)
  rw [m.map_eq] at he
  have ha : Integrable (fun z => f z + f (turn θ z)) (bergman p) := hi.add hj
  have hb := ha.const_mul (2:ℝ)
  refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => sq_nonneg _)
    (show IntegrableOn _ S _ from hb.integrableOn) ?_).trans ?_
  · filter_upwards with z
    have h := norm_pair_sq (Z z) (-Z (turn θ z))
    rw [norm_neg,← sub_eq_add_neg] at h
    exact h
  · refine (setIntegral_le_integral hb
      (Filter.Eventually.of_forall fun z => show 0 ≤ 2*(f z + f (turn θ z)) by
        unfold f; positivity)).trans ?_
    rw [integral_const_mul,integral_add (show Integrable f (bergman p) from hi) hj,← he]
    have h0 : 0 ≤ ∫ z, f z ∂bergman p := integral_nonneg fun _ => sq_nonneg _
    change 2*((∫ z, f z ∂bergman p) + (∫ z, f z ∂bergman p)) ≤
      4096 * fracGap κ (exp X) θ * (∫ z, f z ∂bergman p)
    linarith only [mul_le_mul_of_nonneg_right hl h0]

#print axioms large_angle
end Helson
