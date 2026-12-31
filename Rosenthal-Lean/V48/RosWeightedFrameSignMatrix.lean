import RosWeightedFrameSquareConcentration
import RosWeightedFrameProbabilityReduction
open Finset
namespace RosWeighted
noncomputable section

def frameSignMatrix {k L : ℕ} (ω : Fin L → (Fin k → Bool)) :
    EuclideanSpace ℝ (Fin k) →ₗ[ℝ] EuclideanSpace ℝ (Fin L) :=
  ((WithLp.linearEquiv 2 ℝ (Fin L → ℝ)).symm.toLinearMap).comp
    ({ toFun := fun u s => RosKh.S (fun i => u i) (ω s)
       map_add' := by
         intro u v
         ext s
         change RosKh.S (fun i => u i + v i) (ω s) = RosKh.S (fun i => u i) (ω s) + RosKh.S (fun i => v i) (ω s)
         unfold RosKh.S
         rw [← sum_add_distrib]
         apply sum_congr rfl
         intro i hi
         unfold RosKh.term
         split <;> ring
       map_smul' := by
         intro a u
         ext s
         simp only [RingHom.id_apply,Pi.smul_apply,PiLp.smul_apply,smul_eq_mul]
         change RosKh.S (fun i => a*u i) (ω s) = a*RosKh.S (fun i => u i) (ω s)
         unfold RosKh.S
         rw [mul_sum]
         apply sum_congr rfl
         intro i hi
         unfold RosKh.term
         split <;> ring } : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] (Fin L → ℝ))

theorem frameSignMatrix_apply {k L : ℕ} (ω : Fin L → (Fin k → Bool))
    (u : EuclideanSpace ℝ (Fin k)) (s : Fin L) :
    frameSignMatrix ω u s = RosKh.S (fun i => u i) (ω s) := rfl

theorem frame_sign_good_scale (p B : ℝ) (hp : 2 < p) (hB : 0 ≤ B) {k L : ℕ}
    (ω : Fin L → (Fin k → Bool)) (u : EuclideanSpace ℝ (Fin k))
    (hu : ‖u‖ ≤ 1) (hL : 0 < L)
    (h : ∀ x : EuclideanSpace ℝ (Fin k), ‖x‖ = 1 → u = ‖u‖ • x →
      (1/2)*‖x‖ ≤ ‖frameSignMatrix ω x‖/Real.sqrt L ∧ ‖frameSignMatrix ω x‖/Real.sqrt L ≤ 2 ∧
        ((∑ i, ‖frameSignMatrix ω x i‖^p)/(L:ℝ))^(1/p) ≤ B) :
    (1/2)*‖u‖ ≤ ‖frameSignMatrix ω u‖/Real.sqrt L ∧ ‖frameSignMatrix ω u‖/Real.sqrt L ≤ 2 ∧
      ((∑ i, ‖frameSignMatrix ω u i‖^p)/(L:ℝ))^(1/p) ≤ B := by
  by_cases hzero : u=0
  · subst u
    simp [Real.zero_rpow (by linarith : p ≠ 0), Real.zero_rpow (inv_ne_zero (by linarith : p ≠ 0)),hB]
  have hn : 0 < ‖u‖ := norm_pos_iff.mpr hzero
  let x := ‖u‖⁻¹ • u
  have hx : ‖x‖ = 1 := by
    dsimp [x]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn.le), inv_mul_cancel₀ hn.ne']
  have hux : u = ‖u‖ • x := by
    dsimp [x]; rw [smul_smul,mul_inv_cancel₀ hn.ne',one_smul]
  obtain ⟨hlo,hup,hp'⟩ := h x hx hux
  rw [hx,mul_one] at hlo
  have hnT : ‖frameSignMatrix ω u‖/Real.sqrt L =
      ‖u‖*(‖frameSignMatrix ω x‖/Real.sqrt L) := by
    conv_lhs => rw [hux,map_smul,norm_smul,Real.norm_of_nonneg hn.le,mul_div_assoc]
  refine ⟨?_,?_,?_⟩
  · rw [hnT,mul_comm (1/2:ℝ)]
    exact mul_le_mul_of_nonneg_left hlo hn.le
  · rw [hnT]
    exact (mul_le_mul_of_nonneg_left hup hn.le).trans (by linarith)
  · have hcoord (i : Fin L) : ‖frameSignMatrix ω u i‖ = ‖u‖*‖frameSignMatrix ω x i‖ := by
      conv_lhs => rw [hux,map_smul]
      change ‖‖u‖*frameSignMatrix ω x i‖ = _
      rw [norm_mul,Real.norm_of_nonneg hn.le]
    simp_rw [hcoord,Real.mul_rpow hn.le (norm_nonneg _),← mul_sum,mul_div_assoc]
    rw [Real.mul_rpow (Real.rpow_nonneg hn.le _) (div_nonneg (sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _) (Nat.cast_nonneg _)),
      ← Real.rpow_mul hn.le, mul_one_div_cancel (by linarith : p ≠ 0),Real.rpow_one]
    exact (mul_le_mul_of_nonneg_left hp' hn.le).trans (by nlinarith)

#print axioms frame_sign_good_scale
end
end RosWeighted
