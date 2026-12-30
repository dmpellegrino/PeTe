import ClosedTailOrder
import LaplaceMin

noncomputable section
namespace Helson
open MeasureTheory Set Filter Topology Metric
open scoped Real

def planeEnergy (g : ℂ → ℝ) (z : ℂ) : ℝ :=
  (fderiv ℝ g z 1)^2 + (fderiv ℝ g z Complex.I)^2

/-- The condenser inequality for compactly supported C¹ functions on the disk.
Areas are computed with dτ = dA / (π (1 - |z|²)²). -/
def DiskCapacity : Prop :=
  ∀ g : ℂ → ℝ, ContDiff ℝ 1 g → tsupport g ⊆ ball (0:ℂ) 1 → (∀ z, 0 ≤ g z) →
    ∀ r : ℝ, 0 < r → (∀ z, g z ≤ r) →
    4*π*r^2 * (closedTail g r * (1 + closedTail g r)) ≤
      (layerTail g 0 - closedTail g r) * ∫ z, planeEnergy g z ∂diskArea

def diskExt (F : ℂ → ℝ) (z : ℂ) := if ‖z‖ < 1 then F z else 0

theorem in_disk_area : ∀ᵐ z ∂diskArea, ‖z‖ < 1 := by
  rw [diskArea_open]
  filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with z hz
  rwa [mem_ball, dist_zero_right] at hz

theorem diskExt_in (F : ℂ → ℝ) {z : ℂ} (hz : ‖z‖ < 1) :
    diskExt F =ᶠ[𝓝 z] F := by
  filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hz)] with w hw
  exact if_pos hw

theorem diskExt_out {F u : ℂ → ℝ} (cu : Continuous u)
    (hu : ∀ z, ‖z‖ = 1 → u z = 0) {a : ℝ} (ha : 0 < a)
    (hF : ∀ z, u z ≤ a → F z = 0) {z : ℂ} (hz : 1 ≤ ‖z‖) :
    diskExt F =ᶠ[𝓝 z] (fun _ => 0) := by
  rcases hz.eq_or_lt with h|h
  · have h' : u z < a := by rwa [hu z h.symm]
    filter_upwards [cu.continuousAt.eventually (gt_mem_nhds h')] with w hw
    unfold diskExt
    rw [hF w (le_of_lt hw), ite_self]
  · filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds h)] with w hw
    exact if_neg (not_lt_of_ge (le_of_lt hw))

theorem diskExt_data {F u : ℂ → ℝ} (cu : Continuous u)
    (hu : ∀ z, ‖z‖ = 1 → u z = 0) {a : ℝ} (ha : 0 < a)
    (hF : ∀ z, u z ≤ a → F z = 0) (cf : ∀ z, ‖z‖ < 1 → ContDiffAt ℝ 1 F z) :
    ContDiff ℝ 1 (diskExt F) ∧ tsupport (diskExt F) ⊆ ball (0:ℂ) 1 := by
  constructor
  · apply contDiff_iff_contDiffAt.mpr
    intro z
    by_cases hz : ‖z‖ < 1
    · exact (cf z hz).congr_of_eventuallyEq (diskExt_in F hz)
    · exact contDiffAt_const.congr_of_eventuallyEq (diskExt_out cu hu ha hF (le_of_not_gt hz))
  · intro z hz
    rw [mem_ball, dist_zero_right]
    by_contra! h
    exact (not_mem_tsupport_iff_eventuallyEq.mpr (diskExt_out cu hu ha hF h)) hz

theorem planeEnergy_integrable {g : ℂ → ℝ} (cg : ContDiff ℝ 1 g) :
    Integrable (planeEnergy g) diskArea := by
  have hd := cg.continuous_fderiv le_rfl
  have hc : Continuous (planeEnergy g) :=
    ((hd.clm_apply continuous_const).pow 2).add ((hd.clm_apply continuous_const).pow 2)
  exact hc.continuousOn.integrableOn_compact (isCompact_closedBall _ _)

#print axioms in_disk_area
#print axioms diskExt_in
#print axioms diskExt_out
#print axioms diskExt_data
#print axioms planeEnergy_integrable
end Helson
