import MazurScalar
noncomputable section
namespace Helson
open scoped ComplexConjugate

def mazur (κ : ℝ) (z : ℂ) := (mazurFactor κ ‖z‖ : ℂ)*z

theorem mazur_norm (κ : ℝ) (z : ℂ) : ‖mazur κ z‖ = mazurFactor κ ‖z‖ * ‖z‖ := by
  rw [mazur,norm_mul,Complex.norm_real,Real.norm_of_nonneg]
  exact Real.rpow_nonneg (norm_nonneg _) _

theorem mazur_norm_sq {κ : ℝ} (hk : 1 < κ) (z : ℂ) : ‖mazur κ z‖^2 = ‖z‖^κ := by
  rw [mazur_norm,mazur_square hk (norm_nonneg _)]

theorem mazur_identity (κ : ℝ) (z w : ℂ) :
    ((powerDual κ z - powerDual κ w)*(z-w)).re =
    ‖mazur κ z - mazur κ w‖^2 -
      (mazurFactor κ ‖z‖ - mazurFactor κ ‖w‖)^2 * (z * conj w).re := by
  unfold powerDual mazur
  rw [← mazur_sq (norm_nonneg z),← mazur_sq (norm_nonneg w),Complex.sq_norm,Complex.normSq_apply]
  simp only [Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.sub_im,Complex.conj_re,
    Complex.conj_im,Complex.ofReal_re,Complex.ofReal_im]
  ring

theorem mazur_point {κ : ℝ} (hk : 1 < κ) (hu : κ ≤ 2) (z w : ℂ) :
    0 ≤ ((powerDual κ z - powerDual κ w)*(z-w)).re ∧
    ((powerDual κ z - powerDual κ w)*(z-w)).re ≤ (2/κ)*‖mazur κ z - mazur κ w‖^2 := by
  have hp : 0 < κ := by linarith
  constructor
  · rw [sub_mul,mul_sub,mul_sub,Complex.sub_re,Complex.sub_re,Complex.sub_re,
      powerDual_self hk,powerDual_self hk]
    apply nonneg_of_mul_nonneg_right _ hp
    linarith only [power_tangent hk z w,power_tangent hk w z]
  have h : -(z * conj w).re ≤ ‖z‖*‖w‖ := by
    simpa only [norm_mul,RCLike.norm_conj] using
      (neg_le_abs _).trans (Complex.abs_re_le_norm (z * conj w))
  have hg := mazur_gap hk hu (norm_nonneg z) (norm_nonneg w)
  have ht : 0 ≤ 2/κ-1 := sub_nonneg.mpr ((le_div_iff₀ hp).mpr (by linarith))
  have he := abs_norm_sub_norm_le (mazur κ z) (mazur κ w)
  rw [mazur_norm,mazur_norm] at he
  have hd := pow_le_pow_left₀ (abs_nonneg _) he 2
  rw [sq_abs] at hd
  have hb := (mul_le_mul_of_nonneg_left h (sq_nonneg _)).trans
    (hg.trans (mul_le_mul_of_nonneg_left hd ht))
  rw [mazur_identity]
  linarith only [hb]

#print axioms mazur_point
end Helson
