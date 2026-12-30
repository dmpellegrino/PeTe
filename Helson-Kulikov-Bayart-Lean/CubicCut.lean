import Interior
import Invariance

noncomputable section
namespace Helson
open MeasureTheory
open scoped Real

def cutG (t x : ℝ) := (max (x-t) 0)^2 / 2

def tauWeight (z : ℂ) := (1/π)/(1-‖z‖^2)^2

theorem cut_integrable {p t : ℝ} (hp : 1 < p) (ht : 0 ≤ t) :
    Integrable (fun z => cutG t (diskV p z) * tauWeight z) diskArea := by
  letI : IsFiniteMeasure diskArea := isFiniteMeasure_restrict.mpr measure_closedBall_lt_top.ne
  apply (integrable_const ((1/π)/2)).mono'
  · apply Measurable.aestronglyMeasurable
    unfold cutG diskV tauWeight
    fun_prop
  unfold diskArea
  filter_upwards [ae_restrict_mem Metric.isClosed_closedBall.measurableSet] with z hz
  rw [Metric.mem_closedBall, dist_zero_right] at hz
  have hr : 0 ≤ 1-‖z‖^2 := by nlinarith [norm_nonneg z]
  have hV : diskV p z ≤ 1-‖z‖^2 :=
    Real.rpow_le_self_of_le_one hr (sub_le_self _ (sq_nonneg _)) hp.le
  have hcut : cutG t (diskV p z) ≤ (1-‖z‖^2)^2/2 :=
    div_le_div_of_nonneg_right (pow_le_pow_left₀ (le_max_right _ _)
      (max_le ((sub_le_self _ ht).trans hV) hr) 2) (by norm_num)
  have hn : 0 ≤ tauWeight z := by unfold tauWeight; positivity
  have hc : 0 ≤ cutG t (diskV p z) := by unfold cutG; positivity
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hc hn)]
  refine (mul_le_mul_of_nonneg_right hcut hn).trans ?_
  unfold tauWeight
  rcases hr.eq_or_lt with he|hs
  · rw [← he, zero_pow (by decide : (2:ℕ) ≠ 0), zero_div, zero_mul]
    positivity
  field_simp
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  exact le_of_eq (by ring)

theorem cut_lower_disk {p t : ℝ} (hu : p ≤ 2) (ht : 0 ≤ t) (hb : t ≤ 1)
    (z : ℂ) (hz : z ∈ Metric.closedBall (0 : ℂ) (Real.sqrt ((1-t)/4))) :
    ((1-t)^2/8)*(1/π) ≤ cutG t (diskV p z) * tauWeight z := by
  rw [Metric.mem_closedBall, dist_zero_right, Real.le_sqrt (norm_nonneg _)
    (show 0 ≤ (1-t)/4 by linarith)] at hz
  have hr : 0 < 1-‖z‖^2 := by linarith
  have hV : (1-‖z‖^2)^2 ≤ diskV p z := by
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_ge hr (sub_le_self _ (sq_nonneg _)) hu
  have hmax : (1-t)/2 ≤ max (diskV p z - t) 0 := by
    apply le_trans _ (le_max_left _ _)
    nlinarith [sq_nonneg (‖z‖^2)]
  have hG : (1-t)^2/8 ≤ cutG t (diskV p z) := by
    unfold cutG
    linarith only [pow_le_pow_left₀ (show 0 ≤ (1-t)/2 by linarith) hmax 2]
  have hW : 1/π ≤ tauWeight z := by
    unfold tauWeight
    apply le_div_iff₀ (pow_pos hr 2) |>.mpr
    exact mul_le_of_le_one_right (by positivity) (by nlinarith [sq_nonneg ‖z‖])
  exact mul_le_mul hG hW (by positivity) ((by positivity : 0 ≤ (1-t)^2/8).trans hG)

theorem diskArea_closed {u : ℝ} (hu : 0 ≤ u) (hb : u ≤ 1) :
    diskArea.real (Metric.closedBall (0 : ℂ) (Real.sqrt u)) = u * π := by
  have hsub : Metric.closedBall (0 : ℂ) (Real.sqrt u) ⊆ Metric.closedBall 0 1 :=
    Metric.closedBall_subset_closedBall (by simpa using Real.sqrt_le_sqrt hb)
  rw [diskArea, measureReal_restrict_apply Metric.isClosed_closedBall.measurableSet,
    Set.inter_eq_self_of_subset_left hsub, measureReal_def, Complex.volume_closedBall,
    ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (Real.sqrt_nonneg _),
    Real.sq_sqrt hu]
  simp

theorem cubic_cut {p : ℝ} (hp : 1 < p) (hu : p ≤ 2) (g : ℂ → ℝ)
    (hm : 0 ≤ g 0) (hb : g 0 ≤ 1)
    (hmax : ∀ z : ℂ, ‖z‖ ≤ 1 → diskV p z * g z ≤ g 0)
    (hcut : (∫ z, (cutG (g 0) (diskV p z) - cutG (g 0) (diskV p z * g z)) *
      tauWeight z ∂diskArea) * p ≤ diskDeficit p g) :
    (1-g 0)^3 /32 ≤ diskDeficit p g := by
  letI : IsFiniteMeasure diskArea := isFiniteMeasure_restrict.mpr measure_closedBall_lt_top.ne
  let f := fun z => cutG (g 0) (diskV p z) * tauWeight z
  let B := Metric.closedBall (0 : ℂ) (Real.sqrt ((1-g 0)/4))
  have hi : Integrable f diskArea := cut_integrable hp hm
  have hf (z : ℂ) : 0 ≤ f z := by unfold f cutG tauWeight; positivity
  have he : (∫ z, (cutG (g 0) (diskV p z) - cutG (g 0) (diskV p z * g z)) *
      tauWeight z ∂diskArea) = ∫ z, f z ∂diskArea := by
    apply integral_congr_ae
    unfold diskArea
    filter_upwards [ae_restrict_mem Metric.isClosed_closedBall.measurableSet] with z hz
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    simp [f, cutG, max_eq_right (sub_nonpos.mpr (hmax z hz))]
  rw [he] at hcut
  calc
    _ = ((1-g 0)^2/8)*(1/π) * diskArea.real B := by
      unfold B
      rw [diskArea_closed (by linarith) (by linarith)]
      field_simp
      ring
    _ ≤ ∫ z in B, f z ∂diskArea := setIntegral_ge_of_const_le
      Metric.isClosed_closedBall.measurableSet (measure_ne_top _ _)
      (cut_lower_disk hu hm hb) hi.integrableOn
    _ ≤ ∫ z, f z ∂diskArea := setIntegral_le_integral hi (Filter.Eventually.of_forall hf)
    _ ≤ (∫ z, f z ∂diskArea) * p := le_mul_of_one_le_right (integral_nonneg hf) hp.le
    _ ≤ _ := hcut

#print axioms cut_integrable
#print axioms cut_lower_disk
#print axioms diskArea_closed
#print axioms cubic_cut
end Helson
