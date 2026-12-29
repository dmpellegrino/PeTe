import Ratios
namespace TypicalBH
open MeasureTheory Real Filter Topology
noncomputable section
def qC (m : ℕ) := 2*(m:ℝ)/(m+1)
lemma limitqC : Tendsto qC atTop (𝓝 2) := by
  have h : Tendsto (fun m : ℕ => (m:ℝ)+1) atTop atTop := tendsto_atTop_mono (fun m => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  have hh := tendsto_const_nhds (x := (2:ℝ)) |>.sub (h.inv_tendsto_atTop.const_mul 2)
  rw [mul_zero, sub_zero] at hh
  apply hh.congr'
  filter_upwards with m
  unfold qC
  simp only [Pi.inv_apply]
  field_simp
  ring
def mgC (m : ℕ) (t : ℝ) := ∫ z : ℂ, exp (t*‖z‖^(qC m)) ∂Small.complexGaussian

lemma limitmgC {t : ℝ} (ht : t < 1) :
    Tendsto (fun m => mgC m t) atTop (𝓝 (1/(1-t))) := by
  have h (s : ℝ) (hs : s < 1) := expMoment
    (show Measurable (fun z : ℂ => ‖z‖^2) by fun_prop) Small.gaussian_unitExp hs
  let r := max t 0
  have hr : r < 1 := max_lt ht zero_lt_one
  have hr0 : 0 ≤ r := le_max_right _ _
  have hi : Integrable (fun z : ℂ => exp (r*‖z‖^2)) Small.complexGaussian := by
    by_contra e
    have hz := h r hr
    rw [integral_undef e] at hz
    exact (ne_of_gt (one_div_pos.mpr (sub_pos.mpr hr))) hz.symm
  rw [← h t ht]
  unfold mgC
  refine tendsto_integral_of_dominated_convergence (fun z : ℂ => exp r * exp (r*‖z‖^2))
    (fun m => by
                 have hq : 0 ≤ qC m := by unfold qC; positivity
                 fun_prop) (hi.const_mul _) ?_ ?_
  · intro m
    filter_upwards with z
    rw [Real.norm_of_nonneg (exp_pos _).le, ← exp_add, exp_le_exp]
    have hb : ‖z‖ ^ qC m ≤ 1 + ‖z‖^2 := by
      rcases le_total ‖z‖ 1 with hz|hz
      · exact (rpow_le_one (norm_nonneg _) hz (by unfold qC; positivity)).trans
          (le_add_of_nonneg_right (sq_nonneg _))
      · have hq : qC m ≤ (2:ℕ) := by
          unfold qC
          rw [div_le_iff₀ (by positivity)]
          push_cast
          linarith
        exact (rpow_le_rpow_of_exponent_le hz hq).trans
          (by rw [Real.rpow_natCast]; linarith)
    exact (mul_le_mul (le_max_left t 0) hb (by positivity) hr0).trans_eq (by ring)
  · filter_upwards with z
    have hz := (tendsto_const_nhds (x := ‖z‖)).rpow limitqC (Or.inr (by norm_num))
    simpa using (hz.const_mul t).rexp
#print axioms limitqC
#print axioms limitmgC
end
end TypicalBH

