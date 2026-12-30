import CompactFlux

noncomputable section
namespace Helson
open MeasureTheory

theorem disk_flux {F : ℂ → ℝ} (hc : ContDiff ℝ 1 F)
    (hs : tsupport F ⊆ Metric.ball (0:ℂ) 1) (v : ℂ) :
    Integrable (fun z => fderiv ℝ F z v) diskArea ∧
      (∫ z, fderiv ℝ F z v ∂diskArea) = 0 := by
  have hk : HasCompactSupport F :=
    (isCompact_closedBall (0:ℂ) 1).of_isClosed_subset (isClosed_tsupport F)
      (hs.trans Metric.ball_subset_closedBall)
  obtain ⟨hi,he⟩ := compact_flux hc hk v
  rw [diskArea_open]
  refine ⟨hi.integrableOn, ?_⟩
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero ?_).trans he
  intro z hz
  rw [fderiv_of_not_mem_tsupport ℝ (fun h => hz (hs h))]
  rfl

#print axioms disk_flux
end Helson
