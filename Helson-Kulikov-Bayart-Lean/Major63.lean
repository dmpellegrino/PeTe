import Integrand63
noncomputable section
namespace Helson
open Real MvPolynomial

def major63 (n : ℕ) (a c M : ℝ) (L : ℝ) :=
  M + M * (c*‖L‖) + M * (n*(c/(a-1))) + M/2

theorem major_bound63 {n : ℕ} {p b a c κ M : ℝ} (hb : 1 < b) (ha : 1 < a)
    (hl : a ≤ p) (hc : p ≤ c) (P : MvPolynomial (Fin n) ℂ) (y : Fin n → ℂ)
    (hy : ∀ j, ‖y j‖ < 1)
    (h : let q := polynomialDensity κ P y
         q ≤ M ∧ ‖q*log q‖ ≤ M ∧ ‖(powerDual κ (eval y P)*eval y (weightedOp62 p P)).re‖ ≤ M) :
    ‖integrand63 p κ P y‖ ≤ major63 n a c M (log (∏ j, diskV b (y j))) := by
  let q := polynomialDensity κ P y
  let V := fun t => ∏ j, diskV t (y j)
  have hp := ha.trans_le hl
  have hp0 : 0 < p := by linarith
  have hb0 : 0 < b := by linarith
  have hc0 : 0 < c := hp0.trans_le hc
  have hn : 0 ≤ q := polynomial_nonneg κ P y
  have hM : 0 ≤ M := hn.trans h.1
  have hv (t : ℝ) : 0 < V t := Finset.prod_pos fun j _ => diskV_pos t (hy j)
  have he (t : ℝ) : log (V t) = t * ∑ j, log (1-‖y j‖^2) := by
    rw [show V t = ∏ j, diskV t (y j) from rfl,
      log_prod _ _ (fun j _ => (diskV_pos t (hy j)).ne'), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    exact log_rpow (by nlinarith [hy j,norm_nonneg (y j)] : 0 < 1-‖y j‖^2) t
  have hlog : ‖log (V p)‖ ≤ c*‖log (V b)‖ := by
    rw [he,he b,norm_mul,norm_mul,Real.norm_of_nonneg hp0.le,Real.norm_of_nonneg hb0.le,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hc.trans (le_mul_of_one_le_right hc0.le hb.le)) (norm_nonneg _)
  have hent : ‖ent q (V p)‖ ≤ M + M*(c*‖log (V b)‖) := by
    have eq : ent q (V p) = q*log q + q*log (V p) := by
      by_cases hz : q = 0
      · simp [ent,hz]
      rw [ent,log_mul hz (hv p).ne',mul_add]
    rw [eq]
    refine (norm_add_le _ _).trans (add_le_add h.2.1 ?_)
    rw [norm_mul,Real.norm_of_nonneg hn]
    exact mul_le_mul h.1 hlog (norm_nonneg _) hM
  have hd : p/(p-1) ≤ c/(a-1) :=
    (div_le_div_of_nonneg_right hc (sub_pos.mpr hp).le).trans
      (div_le_div_of_nonneg_left hc0.le (sub_pos.mpr ha) (sub_le_sub_right hl 1))
  unfold integrand63 major63
  rw [norm_div,Real.norm_of_nonneg hp0.le]
  refine (div_le_self (norm_nonneg _) hp.le).trans ?_
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hent ?_)) ?_)
  · change ‖q*((n:ℝ)*(p/(p-1)))‖ ≤ _
    have ht := sub_pos.mpr hp
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ q*((n:ℝ)*(p/(p-1))))]
    exact mul_le_mul h.1 (mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg _)) (by positivity) hM
  · rw [norm_div,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    exact div_le_div_of_nonneg_right h.2.2 (by norm_num)

#print axioms major_bound63
end Helson
