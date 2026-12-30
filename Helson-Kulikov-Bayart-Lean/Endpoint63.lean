import Growth63
noncomputable section
namespace Helson
open MeasureTheory Real MvPolynomial Filter Topology Set
variable {n m : ℕ} {r a b L : ℝ}

theorem endpoint_bound63 (hr : 1 ≤ r) (hb : 1 < b) (hba : b ≤ a) (he : r*a = 2)
    (P : MvPolynomial (Fin n) ℂ) (hm : P.IsHomogeneous m) (hP : P ≠ 0) :
    mass63 r P a ≤ exp (2*multiplierConstant) * (mass63 r P b)^(2/(r*b)) := by
  have hr0 : 0 < r := by linarith
  have ha := hb.trans_le hba
  have ha2 := (le_mul_of_one_le_left (by linarith : 0 ≤ a) hr).trans he.le
  have za : 0 < mass63 r P a :=
    mass_pos63 ha (by linarith : 1 < r*a) _ (path_ne63 r a hP)
  have zb : 0 < mass63 r P b :=
    mass_pos63 hb (hb.trans_le (le_mul_of_one_le_left (by linarith) hr)) _ (path_ne63 r b hP)
  have h := growth63 hr hb hba he.le P hm hP
  rw [he] at h
  have hw : 0 < a-1 := by linarith
  have hx := mul_le_mul_of_nonneg_right (log_le_sub_one_of_pos (by positivity : 0 < 1/(a-1))) hw.le
  rw [log_div one_ne_zero hw.ne',log_one,sub_mul,sub_mul,div_mul_cancel₀ _ hw.ne'] at hx
  have ht : (a-1)*log (exp 2/(a-1)) ≤ 2 := by
    rw [log_div (exp_pos _).ne' hw.ne',log_exp]
    linarith
  apply (log_le_log_iff za (by positivity)).mp
  rw [log_mul (exp_pos _).ne' (rpow_pos_of_pos zb _).ne',log_exp,log_rpow zb]
  rw [div_mul_eq_mul_div]
  linarith only [h,mul_le_mul_of_nonneg_left ht multiplierConstant_pos.le,
    show 2*log (mass63 r P b)/(r*b) = 2*(log (mass63 r P b)/(r*b)) by ring]

theorem endpoint_limit63 (hr : 1 ≤ r) (ha : 1 < a) (he : r*a = 2)
    (P : MvPolynomial (Fin n) ℂ) (hm : P.IsHomogeneous m) (hP : P ≠ 0)
    (hl : Tendsto (mass63 r P) (𝓝[>] 1) (𝓝 L)) :
    mass63 r P a ≤ exp (2*multiplierConstant) * L^(2/r) := by
  have hr0 : 0 < r := by linarith
  have ht : Tendsto (fun b : ℝ => 2/(r*b)) (𝓝[>] 1) (𝓝 (2/r)) := by
    simpa using (tendsto_const_nhds (x := (2:ℝ))).div
      (tendsto_const_nhds.mul (tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto id (𝓝[>] (1:ℝ)) (𝓝 1)))
      (by positivity : r*(1:ℝ) ≠ 0)
  apply le_of_tendsto_of_tendsto tendsto_const_nhds
    (tendsto_const_nhds.mul (hl.rpow ht (Or.inr (by positivity))))
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ha)] with b hb h
  exact endpoint_bound63 hr hb (le_of_lt h) he P hm hP

#print axioms endpoint_bound63
#print axioms endpoint_limit63
end Helson
