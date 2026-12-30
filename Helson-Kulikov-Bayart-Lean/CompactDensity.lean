import ProductLog

noncomputable section
namespace Helson
open MeasureTheory

theorem joint_bdd {n : ℕ} {p : ℝ} (hp : 1 < p) {q : (Fin n → ℂ) → ℝ}
    (cq : Continuous q) : ∃ M : ℝ, ∀ᵐ y ∂bergmanLaw n p, q y ≤ M := by
  obtain ⟨M, hM⟩ := ((isCompact_closedBall (0 : Fin n → ℂ) 1).image cq).bddAbove
  refine ⟨M, ?_⟩
  filter_upwards [interior_ae n hp] with y hy
  apply hM
  refine ⟨y, ?_, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
  exact fun j => (hy j).le

theorem disk_bdd {p : ℝ} (hp : 1 < p) {g : ℂ → ℝ} (cg : Continuous g) :
    ∃ M : ℝ, ∀ᵐ z ∂bergman p, g z ≤ M := by
  obtain ⟨M, hM⟩ := ((isCompact_closedBall (0 : ℂ) 1).image cg).bddAbove
  refine ⟨M, ?_⟩
  filter_upwards [disk_interior hp] with z hz
  apply hM
  refine ⟨z, ?_, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  exact hz.le

#print axioms joint_bdd
#print axioms disk_bdd
end Helson
