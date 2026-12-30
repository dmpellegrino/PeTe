import CubicCut

noncomputable section
namespace Helson
open MeasureTheory
open scoped Real

def diskPatch (a c : ℝ) : ℂ → ℝ :=
  (Metric.closedBall (0:ℂ) a).indicator (fun _ => c)

theorem patch_integrable (a c : ℝ) : Integrable (diskPatch a c) diskArea := by
  letI : IsFiniteMeasure diskArea := isFiniteMeasure_restrict.mpr measure_closedBall_lt_top.ne
  exact (integrable_const c).indicator Metric.isClosed_closedBall.measurableSet

theorem patch_integral {a : ℝ} (ha : 0 ≤ a) (hb : a ≤ 1) (c : ℝ) :
    (∫ z, diskPatch a c z ∂diskArea) = a^2 * π * c := by
  have he := diskArea_closed (sq_nonneg a) (by nlinarith : a^2 ≤ 1)
  rw [Real.sqrt_sq ha] at he
  rw [diskPatch, integral_indicator Metric.isClosed_closedBall.measurableSet, setIntegral_const,
    he, smul_eq_mul]

theorem integrate_gap {r δ : ℝ} (hr : 0 < r) (hs : r ≤ 1/12) (hd : 0 ≤ δ)
    (D H : ℂ → ℝ) (iD : Integrable D diskArea) (iH : Integrable H diskArea)
    (hH : ∫ z, H z ∂diskArea = 0)
    (h : ∀ z : ℂ, ‖z‖ ≤ 1 →
      diskPatch (r/2) (δ*r^2/8*(1/π)) z ≤
        D z + H z + diskPatch (3*r) (δ*r^2/1024*(1/π)) z) :
    δ*r^4/64 ≤ ∫ z, D z ∂diskArea := by
  have h1 : 0 ≤ r/2 := by positivity
  have h2 : 0 ≤ 3*r := by positivity
  have ha : ∀ᵐ z ∂diskArea, ‖z‖ ≤ 1 := by
    unfold diskArea
    filter_upwards [ae_restrict_mem Metric.isClosed_closedBall.measurableSet] with z hz
    rwa [Metric.mem_closedBall, dist_zero_right] at hz
  have hi := integral_mono_ae (patch_integrable (r/2) (δ*r^2/8*(1/π)))
    ((iD.add iH).add (patch_integrable (3*r) (δ*r^2/1024*(1/π)))) (ha.mono h)
  erw [integral_add (iD.add iH) (patch_integrable _ _), integral_add iD iH, hH,
    patch_integral h1 (by linarith), patch_integral h2 (by linarith)] at hi
  have cancel (a c : ℝ) : a^2 * π * (c*(1/π)) = a^2*c := by
    have hn := Real.pi_pos.ne'
    field_simp
    ring
  rw [cancel, cancel] at hi
  linarith only [hi, mul_nonneg hd (show 0 ≤ r^4 by positivity)]

#print axioms patch_integrable
#print axioms patch_integral
#print axioms integrate_gap
end Helson
