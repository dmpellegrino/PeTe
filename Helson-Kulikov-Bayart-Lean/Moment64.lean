import Endpoint63
noncomputable section
namespace Helson
open MeasureTheory Set Real Finset

theorem product64 (w : ℝ) (k : ℕ) :
    (∏ j ∈ range (k+1), (w+j)) = w * (k.factorial : ℝ) * b w k := by
  induction k with
  | zero => simp [b]
  | succ k ih =>
    rw [prod_range_succ,ih,Nat.factorial_succ]
    simp only [b,prod_range_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    field_simp
    ring

theorem beta64 {p : ℝ} (hp : 1 < p) (k : ℕ) :
    (∫ t in (0:ℝ)..1, t^(p-2) * (1-t)^k) =
      (k.factorial : ℝ) / ∏ j ∈ range (k+1), (p-1+j) := by
  have he := Complex.betaIntegral_eval_nat_add_one_right
    (u := ((p-1 : ℝ) : ℂ)) (by rw [Complex.ofReal_re]; linarith) k
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal,Complex.ofReal_div,Complex.ofReal_natCast,
    Complex.ofReal_prod]
  simp_rw [Complex.ofReal_add,Complex.ofReal_natCast]
  rw [← he,Complex.betaIntegral]
  apply intervalIntegral.integral_congr
  intro x hx
  rw [Set.uIcc_of_le zero_le_one] at hx
  dsimp only
  rw [Complex.ofReal_mul,Complex.ofReal_cpow hx.1,Complex.ofReal_pow,Complex.ofReal_sub 1 x,
    Complex.ofReal_one,add_sub_cancel_right,Complex.cpow_natCast,
    show ((p-2:ℝ):ℂ) = ((p-1:ℝ):ℂ) - 1 by push_cast; ring]

theorem moment64 {p : ℝ} (hp : 1 < p) (k : ℕ) :
    (∫ z, (‖z‖^2)^k ∂bergman p) = (b (p-1) k)⁻¹ := by
  rw [bergman_integral hp]
  let f := fun t : ℝ => t^(p-2)*(1-t)^k
  have mf : Measurable f := by unfold f; fun_prop
  have h (z : ℂ) : radialWeight p (‖z‖^2) • (‖z‖^2)^k =
      (p-1)/π * f (1-‖z‖^2) := by
    simp [radialWeight,smul_eq_mul,f,mul_assoc]
  simp_rw [h]
  rw [integral_const_mul,disk_flip f mf,← intervalIntegral.integral_of_le zero_le_one]
  unfold f
  rw [beta64 hp k,product64]
  have h1 : 0 < p-1 := sub_pos.mpr hp
  have h2 : 0 < (k.factorial : ℝ) := by exact_mod_cast k.factorial_pos
  have h3 : 0 < b (p-1) k := by unfold b; exact Finset.prod_pos fun i _ => by positivity
  field_simp
  ring

#print axioms moment64
end Helson
