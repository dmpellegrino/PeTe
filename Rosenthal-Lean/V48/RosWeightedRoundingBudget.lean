import RosWeightedRounding
open Finset
namespace RosWeighted
noncomputable section

theorem inverse_square_step (x : ℝ) (hx : 0 < x) :
    1/(x+1)^2 ≤ 1/x - 1/(x+1) := by
  have h1 : 0 < x+1 := by linarith
  calc
    _ ≤ 1/(x*(x+1)) := one_div_le_one_div_of_le (mul_pos hx h1) (by nlinarith)
    _ = _ := by field_simp [ne_of_gt hx,ne_of_gt h1] <;> ring

theorem inverse_square_prefix (R : ℝ) (hR : 0 < R) (n : ℕ) :
    ∑ j ∈ range n, 1/(R+(j:ℝ)+1)^2 ≤ 1/R - 1/(R+n) := by
  induction n with
  | zero => simp
  | succ n hn =>
    rw [sum_range_succ, Nat.cast_succ]
    have h := inverse_square_step (R+n) (by positivity)
    rw [← add_assoc]
    linarith

theorem rounding_mesh_budget (R B : ℝ) (hR : 0 < R) (hB : 0 ≤ B) (n : ℕ) :
    ∑ j ∈ range n, B*(R/(R+(j:ℝ)+1))^2 ≤ B*R := by
  have hs := inverse_square_prefix R hR n
  have hs' : ∑ j ∈ range n, 1/(R+(j:ℝ)+1)^2 ≤ 1/R :=
    hs.trans (sub_le_self _ (by positivity))
  calc
    _ = (B*R^2)*(∑ j ∈ range n, 1/(R+(j:ℝ)+1)^2) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro j hj
      rw [div_pow]
      ring
    _ ≤ (B*R^2)*(1/R) := mul_le_mul_of_nonneg_left hs' (by positivity)
    _ = _ := by field_simp; ring

def roundComplex (d : ℝ) (z : ℂ) : ℂ :=
  ⟨roundTowardZero d z.re, roundTowardZero d z.im⟩

theorem roundComplex_mass (d : ℝ) (hd : 0 < d) (z : ℂ) :
    ‖roundComplex d z‖^2 ≤ ‖z‖^2 := by
  rw [Complex.sq_norm,Complex.sq_norm]
  simp only [Complex.normSq_apply,roundComplex]
  nlinarith [round_sq_le d z.re hd,round_sq_le d z.im hd]

theorem roundComplex_error (d : ℝ) (hd : 0 < d) (z : ℂ) :
    ‖z-roundComplex d z‖ ≤ 2*d := by
  have h1 := (round_abs_error d z.re hd).2
  have h2 := (round_abs_error d z.im hd).2
  have h3 : ‖z-roundComplex d z‖^2 ≤ (2*d)^2 := by
    rw [Complex.sq_norm]
    simp only [Complex.normSq_apply,Complex.sub_re,Complex.sub_im,roundComplex]
    have h4 := mul_self_le_mul_self (abs_nonneg _) h1.le
    have h5 := mul_self_le_mul_self (abs_nonneg _) h2.le
    nlinarith [sq_abs (z.re-roundTowardZero d z.re),sq_abs (z.im-roundTowardZero d z.im),sq_nonneg d]
  nlinarith [norm_nonneg (z-roundComplex d z)]

#print axioms rounding_mesh_budget
#print axioms roundComplex_mass
#print axioms roundComplex_error
end
end RosWeighted
