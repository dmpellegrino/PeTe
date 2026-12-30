import DiskValues
import LayerBergman
import LayerLog
import LayerCut

noncomputable section
namespace Helson
open MeasureTheory Set

structure LayerData (p : ℝ) (u : ℂ → ℝ) (E : ℝ) : Prop where
  meas : Measurable u
  range : ∀ᵐ z ∂diskArea, u z ∈ Icc (0:ℝ) 1
  massInt : Integrable (fun z => u z * tauWeight z) diskArea
  tailInt : IntegrableOn (layerTail u) (Ioc (0:ℝ) 1)
  logInt : IntegrableOn (fun x => Real.log x * layerTail u x) (Ioc (0:ℝ) 1)
  mass : (p-1) * (∫ x in Ioc (0:ℝ) 1, layerTail u x) = 1
  logMass : (p-1) * (∫ x in Ioc (0:ℝ) 1, Real.log x * layerTail u x) = E-1

theorem distribution_data {p : ℝ} (hp : 1 < p) {g : ℂ → ℝ} (mg : Measurable g)
    (hg : ∀ z, 0 ≤ g z) (bg : ∃ M : ℝ, ∀ᵐ z ∂bergman p, g z ≤ M)
    (ng : ∫ z, g z ∂bergman p = 1) (hv : ∀ z, ‖z‖ < 1 → diskV p z * g z ≤ 1) :
    LayerData p (fun z => diskV p z*g z) (∫ z, ent (g z) (diskV p z) ∂bergman p) := by
  let u := fun z => diskV p z*g z
  obtain ⟨iu,il,hm,he⟩ := layer_bergman hp mg hg bg ng
  have mu : Measurable u := by unfold u diskV; fun_prop
  have hu : ∀ᵐ z ∂diskArea, u z ∈ Icc (0:ℝ) 1 := by
    rw [diskArea_open]
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with z hz
    rw [Metric.mem_ball, dist_zero_right] at hz
    exact ⟨mul_nonneg (diskV_pos p hz).le (hg z), hv z hz⟩
  obtain ⟨hi,hI⟩ := layer_mass mu hu iu
  obtain ⟨hl,hL⟩ := layer_log mu hu iu il
  refine ⟨mu,hu,iu,hi,hl,by rw [hI]; exact hm,?_⟩
  have heq (z : ℂ) : (u z * Real.log (u z) - u z) * tauWeight z =
      (u z * Real.log (u z)) * tauWeight z - u z * tauWeight z := sub_mul _ _ _
  simp_rw [heq] at hL
  change (p-1)*(∫ x in Ioc (0:ℝ) 1, Real.log x * layerTail u x) = _
  rw [hL, integral_sub il iu, mul_sub, he, hm]

theorem reference_data {p : ℝ} (hp : 1 < p) :
    LayerData p (diskV p) (-(p/(p-1))) := by
  letI := bergman_probability hp
  have hb : ∀ z : ℂ, ‖z‖ < 1 → diskV p z*1 ≤ 1 := by
    intro z hz
    rw [mul_one]
    exact Real.rpow_le_one (by nlinarith [norm_nonneg z]) (sub_le_self _ (sq_nonneg _))
      (by linarith)
  have h := distribution_data hp (g := fun _ => 1) measurable_const (fun _ => zero_le_one)
    ⟨1,Filter.Eventually.of_forall fun _ => le_rfl⟩ (by simp) hb
  simpa only [ent, one_mul, mul_one, disk_log_value hp] using h

#print axioms distribution_data
#print axioms reference_data
end Helson
