import SmoothRamp
import DiskCapacity

noncomputable section
namespace Helson
open MeasureTheory Filter Topology Set
open scoped Real

theorem ramp_family {t : ℝ} (ht : 0 < t) :
    ∃ γ : ℝ → ℝ → ℝ, ∀ᶠ h in 𝓝[>] (0:ℝ), ContDiff ℝ 1 (γ h) ∧
      (∀ x, 0 ≤ γ h x ∧ γ h x ≤ h/(1+h)) ∧
      (∀ x, 0 ≤ deriv (γ h) x ∧ deriv (γ h) x ≤ 1) ∧
      (∀ x, x ≤ t-h → γ h x = 0) ∧ (∀ x, t ≤ x → γ h x = h/(1+h)) := by
  have H (h : ℝ) (hh : 0 < h) := exists_ramp (a := t-h) (b := t) (r := h/(1+h))
    (by linarith) (by positivity)
    (by rw [show t - (t-h) = h by ring]; exact div_lt_self hh (by linarith))
  choose! γ hc hg hd hl hu using H
  refine ⟨γ, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT ht] with h hh
  refine ⟨hc h hh.1, fun x => ⟨(hg h hh.1 x).1, ?_⟩, hd h hh.1, hl h hh.1, hu h hh.1⟩
  have hm := monotone_of_deriv_nonneg ((hc h hh.1).differentiable le_rfl)
    (fun y => (hd h hh.1 y).1)
  rcases le_total x t with hxt|hxt
  · exact (hm hxt).trans (hu h hh.1 _ le_rfl).le
  · exact (hu h hh.1 _ hxt).le

theorem ramp_compact {g : ℂ → ℝ} {γ : ℝ → ℝ} {r : ℝ} (cg : ContDiff ℝ 1 g)
    (hs : tsupport g ⊆ Metric.ball (0:ℂ) 1)
    (hc : ContDiff ℝ 1 γ) (hz : γ 0 = 0) (hr : 0 < r)
    (hb : ∀ x, 0 ≤ γ x ∧ γ x ≤ r) :
    ContDiff ℝ 1 (fun z => γ (g z) / r) ∧
    tsupport (fun z => γ (g z) / r) ⊆ Metric.ball (0:ℂ) 1 ∧
    ∀ z, γ (g z) / r ∈ Icc (0:ℝ) 1 := by
  have hs' : tsupport (fun z => γ (g z) / r) ⊆ tsupport g := by
    apply closure_mono
    intro z h
    change γ (g z) / r ≠ 0 at h
    change g z ≠ 0
    intro e
    exact h (by rw [e, hz, zero_div])
  exact ⟨(hc.comp cg).div_const r, hs'.trans hs, fun z =>
    ⟨div_nonneg (hb _).1 hr.le, (div_le_one hr).mpr (hb _).2⟩⟩

#print axioms ramp_family
#print axioms ramp_compact
end Helson
