import CutSupport
import ProductLog

noncomputable section
namespace Helson
open MeasureTheory

/-- The one-variable cut inequality from the entropy comparison. -/
def DiskCuts (p : ℝ) (g : ℂ → ℝ) : Prop :=
  ∀ t ∈ Set.Ioc (0:ℝ) 1, (∫ z,
    (cutG t (diskV p z) - cutG t (diskV p z * g z)) * tauWeight z ∂diskArea) * p ≤
    diskDeficit p g

/-- Local estimates at a weighted maximum. H is the holomorphic function
whose real part gives the first variation. -/
def LocalExpansion (C : ℝ) (g : ℂ → ℝ) : Prop :=
  ∃ H : ℂ → ℂ, DifferentiableOn ℂ H (Metric.closedBall 0 1) ∧ H 0 = 0 ∧
    ∀ z : ℂ, ‖z‖ ≤ 1/4 →
      |(H z).re| ≤ C * Real.sqrt (1-g 0) * ‖z‖^2 ∧
      0 ≤ g z - g 0 - (H z).re ∧ g z - g 0 - (H z).re ≤ C*(1-g 0)*‖z‖

def localRadius (C : ℝ) := 1/(1024*C)
def splitDeficit (C : ℝ) := (localRadius C)^4
def stabilityConstant (C : ℝ) := max (64/(localRadius C)^4) (32/(splitDeficit C)^2)

theorem radius_control {C : ℝ} (hc : 1 ≤ C) :
    0 < localRadius C ∧ localRadius C ≤ 1/12 ∧ C*localRadius C ≤ 1/1024 := by
  have hc' : 0 < C := by linarith
  unfold localRadius
  refine ⟨by positivity, one_div_le_one_div_of_le (by norm_num) (by linarith), ?_⟩
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

theorem stability_pos {C : ℝ} (hc : 1 ≤ C) : 0 < stabilityConstant C := by
  have hr := (radius_control hc).1
  exact lt_of_lt_of_le (by positivity : 0 < 64/(localRadius C)^4) (le_max_left _ _)

theorem center_positive {p : ℝ} (hp : 1 < p) (g : ℂ → ℝ)
    (ng : ∫ z, g z ∂bergman p = 1)
    (hmax : ∀ z : ℂ, ‖z‖ ≤ 1 → diskV p z * g z ≤ g 0) : 0 < g 0 := by
  by_contra! h
  have hn : ∀ᵐ z ∂bergman p, g z ≤ 0 := by
    filter_upwards [disk_interior hp] with z hz
    exact nonpos_of_mul_nonpos_right ((hmax z hz.le).trans h) (diskV_pos p hz)
  have := integral_nonpos_of_ae hn
  linarith

theorem two_ranges {C δ D : ℝ} (hc : 1 ≤ C) (hd : 0 ≤ δ)
    (hcubic : δ^3/32 ≤ D)
    (hsmall : δ ≤ splitDeficit C → δ*(localRadius C)^4/64 ≤ D) :
    δ ≤ stabilityConstant C * D := by
  have hr := (radius_control hc).1
  have ht : 0 < splitDeficit C := by unfold splitDeficit; positivity
  have hD : 0 ≤ D := (by positivity : 0 ≤ δ^3/32).trans hcubic
  rcases le_total δ (splitDeficit C) with h|h
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left _ _) hD)
    rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hr 4)]
    linarith only [hsmall h]
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) hD)
    rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos ht 2)]
    linarith only [hcubic, mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.le h 2) hd]

#print axioms radius_control
#print axioms stability_pos
#print axioms center_positive
#print axioms two_ranges
end Helson
