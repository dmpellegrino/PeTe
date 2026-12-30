import DiskMap

noncomputable section
namespace Helson
open scoped ComplexConjugate

/-- A holomorphic comparison function, with the same boundary modulus. -/
def BoundaryWitness (v : ℂ → ℝ) :=
  ∃ G : ℂ → ℂ, DiffContOnCl ℂ G (Metric.ball 0 1) ∧ v 0 ≤ ‖G 0‖ ∧
    ∀ u : ℂ, ‖u‖ = 1 → ‖G u‖ = v u

theorem witness_const (c : ℝ) (hc : 0 ≤ c) : BoundaryWitness (fun _ => c) := by
  refine ⟨fun _ => (c : ℂ), diffContOnCl_const, ?_, ?_⟩
  · simp [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc]
  · intro u _
    simp [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc]

theorem witness_mul {v h : ℂ → ℝ} (hv : BoundaryWitness v) (hh : BoundaryWitness h)
    (h0 : 0 ≤ h 0) : BoundaryWitness (fun u => v u * h u) := by
  obtain ⟨F,dF,bF,eF⟩ := hv
  obtain ⟨G,dG,bG,eG⟩ := hh
  refine ⟨fun u => F u * G u, dF.smul dG, ?_, ?_⟩
  · rw [norm_mul]
    exact mul_le_mul bF bG h0 (norm_nonneg _)
  · intro u hu
    rw [norm_mul, eF u hu, eG u hu]

theorem witness_denom {w z : ℂ} (hw : ‖w‖ < 1) (hz : ‖z‖ ≤ 1) (a : ℝ) :
    BoundaryWitness (fun u => (‖1+conj w*(u*z)‖^a)⁻¹) := by
  let D := fun u : ℂ => 1+conj w*(u*z)
  have hd : DifferentiableOn ℂ D (Metric.closedBall 0 1) := by unfold D; fun_prop
  have hm : ∀ u ∈ Metric.closedBall (0:ℂ) 1, D u ∈ Complex.slitPlane := by
    intro u hu
    rw [Metric.mem_closedBall, dist_zero_right] at hu
    apply Complex.mem_slitPlane_of_norm_lt_one
    rw [norm_mul, RCLike.norm_conj, norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _)
      ((mul_le_of_le_one_right (norm_nonneg _) hz).trans hu)).trans_lt hw
  refine ⟨fun u => (D u)^(((-a : ℝ) : ℂ)), (hd.cpow_const hm).diffContOnCl_ball
    (Set.Subset.refl _), ?_, ?_⟩
  · rw [Complex.norm_cpow_real, Real.rpow_neg (norm_nonneg _)]
  · intro u _
    rw [Complex.norm_cpow_real, Real.rpow_neg (norm_nonneg _)]

theorem witness_jac {w z : ℂ} (hw : ‖w‖ < 1) (hz : ‖z‖ ≤ 1) (b : ℝ) :
    BoundaryWitness (fun u => jac w (u*z)^b) := by
  have hw' : 0 ≤ 1 - ‖w‖^2 := by nlinarith [norm_nonneg w]
  have eq (u : ℂ) : jac w (u*z)^b =
      (1-‖w‖^2)^b * (‖1+conj w*(u*z)‖^((2:ℝ)*b))⁻¹ := by
    rw [jac, Real.div_rpow hw' (sq_nonneg _), Real.rpow_mul (norm_nonneg _),
      Real.rpow_two, div_eq_mul_inv]
  simp_rw [eq]
  exact witness_mul (witness_const _ (Real.rpow_nonneg hw' _)) (witness_denom hw hz _) (by positivity)

#print axioms witness_const
#print axioms witness_mul
#print axioms witness_denom
#print axioms witness_jac
end Helson
