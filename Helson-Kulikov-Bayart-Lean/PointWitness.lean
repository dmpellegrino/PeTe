import PolynomialWitness

noncomputable section
namespace Helson
open Polynomial

/-- Move a disk comparison function from the origin to any interior point. -/
theorem point_witness {a : ℝ} (ha : 0 < a) (Q : ℂ[X]) {v : ℂ} (hv : ‖v‖ < 1) :
    ∃ G : ℂ → ℂ, DiffContOnCl ℂ G (Metric.ball 0 1) ∧ ‖Q.eval v‖^a ≤ ‖G v‖ ∧
      ∀ u : ℂ, ‖u‖ = 1 → ‖G u‖ = ‖Q.eval u‖^a := by
  obtain ⟨H,dH,hH,eH⟩ := witness_poly hv (show ‖(1:ℂ)‖ ≤ 1 by simp) Q ha
  have hn : ‖-v‖ < 1 := by rwa [norm_neg]
  have hd : DifferentiableOn ℂ (phi (-v)) (Metric.closedBall 0 1) := by
    intro z hz
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    exact (phi_deriv hn hz).differentiableAt.differentiableWithinAt
  have hmap : Set.MapsTo (phi (-v)) (Metric.ball 0 1) (Metric.ball 0 1) := by
    intro z hz
    rw [Metric.mem_ball, dist_zero_right] at hz ⊢
    exact phi_open hn hz
  refine ⟨H ∘ phi (-v), dH.comp (hd.diffContOnCl_ball (Set.Subset.refl _)) hmap, ?_, ?_⟩
  · simpa [phi] using hH
  · intro u hu
    have h := phi_balance hn hu.le
    rw [hu, one_pow, sub_self, mul_zero] at h
    have h1 : ‖phi (-v) u‖ = 1 := by nlinarith [norm_nonneg (phi (-v) u)]
    have h2 := phi_left hn hu.le
    rw [neg_neg] at h2
    simp only [Function.comp_apply, eH _ h1, mul_one, h2]

#print axioms point_witness
end Helson
