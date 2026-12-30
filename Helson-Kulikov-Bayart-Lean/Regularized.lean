import RejectionKL
noncomputable section
namespace Helson
open scoped RealInnerProductSpace
open ContinuousLinearMap
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

def regularCoeff (A : E →L[ℝ] F) (b ρ : ℝ) (G : F) :=
  (b+ρ)⁻¹ • A.adjoint G

theorem square_minimum (A : E →L[ℝ] F) {b ρ : ℝ}
    (hA : ∀ x, ‖A x‖^2 = b*‖x‖^2) (hn : 0 < b+ρ) (G : F) (u : E) :
    let ξ := regularCoeff A b ρ G
    ‖G-A u‖^2 + ρ*‖u‖^2 =
      (‖G‖^2 - (b+ρ)*‖ξ‖^2) + (b+ρ)*‖u-ξ‖^2 := by
  intro ξ
  have he : ⟪G,A u⟫ = (b+ρ)*⟪u,ξ⟫ := by
    rw [← adjoint_inner_left, real_inner_comm ξ u]
    unfold ξ regularCoeff
    rw [real_inner_smul_left,mul_inv_cancel_left₀ hn.ne']
  rw [norm_sub_sq_real,norm_sub_sq_real u,he,hA]
  ring

theorem regular_error (A : E →L[ℝ] F) {b : ℝ} (hb : 0 ≤ b)
    (hA : ∀ x, ‖A x‖^2 = b*‖x‖^2) (G : F) (u : E) (hu : ‖u‖ ≤ 1) :
    let ρ := ‖G-A u‖^2
    let ξ := regularCoeff A b ρ G
    0 ≤ ‖G‖^2 - ⟪G,A ξ⟫ ∧ ‖G‖^2 - ⟪G,A ξ⟫ ≤ 2*ρ ∧ ‖ξ‖^2 ≤ 2 := by
  intro ρ ξ
  have hr : 0 ≤ ρ := sq_nonneg _
  have hu2 : ‖u‖^2 ≤ 1 := by nlinarith [norm_nonneg u]
  rcases (add_nonneg hb hr).eq_or_lt with h|h
  · have hz : ξ = 0 := by unfold ξ regularCoeff; rw [← h,inv_zero,zero_smul]
    have ha : A u = 0 := norm_eq_zero.mp (by nlinarith [hA u])
    have hg : G = 0 := by
      have hρ : ρ = 0 := by linarith
      unfold ρ at hρ
      rw [ha,sub_zero] at hρ
      exact norm_eq_zero.mp (by nlinarith)
    rw [hz,hg]
    simp [hr]
  have hi : ⟪G,A ξ⟫ = (b+ρ)*‖ξ‖^2 := by
    have hE : A.adjoint G = (b+ρ) • ξ := by
      unfold ξ regularCoeff
      rw [smul_inv_smul₀ h.ne']
    rw [← adjoint_inner_left,hE,real_inner_smul_left,real_inner_self_eq_norm_sq]
  have h1 := square_minimum A hA h G u
  have h2 := square_minimum A hA h G ξ
  change ρ + ρ*‖u‖^2 = ‖G‖^2 - (b+ρ)*‖ξ‖^2 + (b+ρ)*‖u-ξ‖^2 at h1
  change ‖G-A ξ‖^2 + ρ*‖ξ‖^2 = ‖G‖^2 - (b+ρ)*‖ξ‖^2 + (b+ρ)*‖ξ-ξ‖^2 at h2
  rw [sub_self,norm_zero] at h2
  have he : ‖G‖^2 - (b+ρ)*‖ξ‖^2 ≤ 2*ρ := by
    linarith [mul_le_mul_of_nonneg_left hu2 hr,mul_nonneg h.le (sq_nonneg ‖u-ξ‖)]
  rw [hi]
  refine ⟨by linarith [sq_nonneg ‖G-A ξ‖,mul_nonneg hr (sq_nonneg ‖ξ‖)],he,?_⟩
  rcases hr.eq_or_lt with hr0|hr0
  · have h0 : ‖u-ξ‖^2 = 0 := by
      apply (mul_eq_zero.mp (show (b+ρ)*‖u-ξ‖^2 = 0 by
        rw [← hr0] at h1 h2 ⊢; nlinarith [sq_nonneg ‖G-A ξ‖,mul_nonneg hb (sq_nonneg ‖u-ξ‖)])).resolve_left h.ne'
    have hu' : u = ξ := sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith))
    rw [← hu']; linarith
  · apply le_of_mul_le_mul_left _ hr0
    linarith [sq_nonneg ‖G-A ξ‖]

#print axioms regular_error
end Helson
