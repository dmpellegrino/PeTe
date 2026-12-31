import RosComplex
import Mathlib.Tactic.Positivity
open scoped ENNReal
open RosComplex
namespace RosNorm

variable {p : ℝ≥0∞} {n N : ℕ} {w a K : ℝ}

lemma lp_pow (hp : 0 < p.toReal) (x : Fin n → ℝ) :
    lp p x ^ p.toReal = ∑ i, |x i|^p.toReal := by
  unfold lp
  rw [PiLp.norm_eq_sum hp, one_div, Real.rpow_inv_rpow
    (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _) hp.ne']
  simp [Real.norm_eq_abs]

lemma eucl_pow (x : Fin n → ℝ) (q : ℝ) :
    lp 2 x ^ q = (∑ i, x i ^ 2)^(q/2) := by
  unfold lp
  rw [PiLp.norm_eq_sum (by simp : 0 < (2:ℝ≥0∞).toReal),
    ← Real.rpow_mul (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _)]
  simp [Real.norm_eq_abs, Real.rpow_two, sq_abs, show 2⁻¹*q = q/2 by ring]

lemma ros_pow [Fact (1 ≤ p)] (hp : 0 < p.toReal) (hw : 0 ≤ w) (x : Fin n → ℝ) :
    ros p w x ^ p.toReal =
    max (∑ i, |x i|^p.toReal) (w^p.toReal * (∑ i, x i ^ 2)^(p.toReal/2)) := by
  have h₁ : 0 ≤ lp p x := norm_nonneg _
  have h₂ : 0 ≤ lp 2 x := norm_nonneg _
  rw [← lp_pow hp, ← eucl_pow, ← Real.mul_rpow hw h₂]
  unfold ros
  rcases le_total (lp p x) (w * lp 2 x) with h|h
  · rw [max_eq_right h, max_eq_right (Real.rpow_le_rpow h₁ h hp.le)]
  · rw [max_eq_left h, max_eq_left (Real.rpow_le_rpow (mul_nonneg hw h₂) h hp.le)]

lemma scale_lp (hp : 0 < p.toReal) (ha : 0 < a) (x : Fin n → ℝ) :
    lp p (a^(1/p.toReal) • x) ^ p.toReal = a * (∑ i, |x i|^p.toReal) := by
  rw [lp_pow hp, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos ha _),
    Real.mul_rpow (by positivity) (abs_nonneg _), one_div, Real.rpow_inv_rpow ha.le hp.ne']

theorem normalise [Fact (1 ≤ p)] (hp : 2 < p.toReal) (hw : 0 ≤ w) (ha : 0 < a)
    (hK : 1 ≤ K) (T : (Fin n → ℝ) →ₗ[ℝ] (Fin N → ℝ))
    (hT : ∀ x, let U := max (∑ i, |x i|^p.toReal) (w^p.toReal * (∑ i, x i ^ 2)^(p.toReal/2));
                U ≤ a*(∑ i, |T x i|^p.toReal) ∧ a*(∑ i, |T x i|^p.toReal) ≤ K * U) :
    ∃ S : (Fin n → ℝ) →ₗ[ℝ] (Fin N → ℝ), ∀ x,
      1 * ros p w x ≤ lp p (S x) ∧ lp p (S x) ≤ K^(1/p.toReal) * ros p w x := by
  have hp' : 0 < p.toReal := by linarith
  have hk : 0 < K := by linarith
  refine ⟨a^(1/p.toReal) • T, ?_⟩
  intro x
  have hr : 0 ≤ ros p w x := le_max_of_le_left (norm_nonneg _)
  have hs : 0 ≤ lp p (a^(1/p.toReal) • T x) := norm_nonneg _
  rw [one_mul, LinearMap.smul_apply,
    ← Real.rpow_le_rpow_iff hr hs hp', ← Real.rpow_le_rpow_iff hs (by positivity) hp',
    Real.mul_rpow (by positivity) hr, scale_lp hp' ha, ros_pow hp' hw,
    one_div, Real.rpow_inv_rpow hk.le hp'.ne']
  exact hT x

#print axioms normalise
end RosNorm
