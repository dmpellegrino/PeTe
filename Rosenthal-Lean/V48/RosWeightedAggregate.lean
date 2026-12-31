import RosWeightedTarget

open scoped ENNReal
open Finset
namespace RosWeighted
noncomputable section
variable {n N : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)]

theorem weighted_rows (hp : 2 < p.toReal) (w z : Fin n → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hw' : ∀ i, w i ≤ 1) (hz : ∀ i, 0 ≤ z i)
    {H : ℝ} (hH : 0 ≤ H) (hwz : ∀ i, w i ^ 2 * z i ≤ H)
    (T : (Fin n → ℝ) →ₗ[ℝ] (Fin N → ℝ))
    (hT : ∀ x, RosComplex.lp p (T x) ≤ X p w x) :
    (∑ j, (∑ i, T (Pi.single i 1) j ^ 2 * z i)^(p.toReal/2)) ≤
      Real.sqrt (N : ℝ) * (∑ i, z i ^ p.toReal)^(1/2 : ℝ) + (N:ℝ) * H^(p.toReal/2) := by
  let a : Fin N → Fin n → ℝ := fun j i => T (Pi.single i 1) j
  let A : Fin N → ℝ := fun j => ∑ i, |a j i|^p.toReal * z i^p.toReal
  have hA (j : Fin N) : 0 ≤ A j := sum_nonneg fun i _ =>
    mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (hz i) _)
  have hp0 : 0 < p.toReal := by linarith
  have he (j : Fin N) :
      RosComplex.lp p (fun i => a j i * z i) ^ (p.toReal/2) = Real.sqrt (A j) := by
    have h : RosComplex.lp p (fun i => a j i * z i)^p.toReal = A j := by
      rw [RosNorm.lp_pow hp0]
      apply sum_congr rfl
      intro i _
      rw [abs_mul, abs_of_nonneg (hz i), Real.mul_rpow (abs_nonneg _) (hz i)]
    rw [Real.sqrt_eq_rpow, ← h, ← Real.rpow_mul (show 0 ≤ RosComplex.lp p (fun i => a j i * z i) from norm_nonneg _)]
    congr 1
    ring
  have hrow (j : Fin N) :
      (∑ i, a j i ^ 2 * z i)^(p.toReal/2) ≤ Real.sqrt (A j) + H^(p.toReal/2) := by
    have h := weighted_row p hp w z hz hH hwz T hT j
    dsimp only at h
    change (∑ i, a j i ^ 2 * z i)^(p.toReal/2) ≤
      RosComplex.lp p (fun i => a j i * z i)^(p.toReal/2) + H^(p.toReal/2) at h
    rwa [he j] at h
  have hsum : ∑ j, A j ≤ ∑ i, z i ^ p.toReal := by
    unfold A
    rw [sum_comm]
    simp_rw [← sum_mul]
    apply sum_le_sum
    intro i _
    simpa only [one_mul] using mul_le_mul_of_nonneg_right
      (column_bound p hp0 w hw hw' T hT i) (Real.rpow_nonneg (hz i) p.toReal)
  have hcs := Real.sum_sqrt_mul_sqrt_le (f := fun _ : Fin N => (1:ℝ)) (g := A)
    univ (fun _ => zero_le_one) (fun j => hA j)
  simp only [Real.sqrt_one, one_mul, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hcs
  have hcs' : (∑ j, Real.sqrt (A j)) ≤ Real.sqrt (N:ℝ) * (∑ i, z i ^ p.toReal)^(1/2:ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    exact hcs.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsum) (Real.sqrt_nonneg _))
  calc
    _ ≤ ∑ j, (Real.sqrt (A j) + H^(p.toReal/2)) := sum_le_sum fun j _ => hrow j
    _ = (∑ j, Real.sqrt (A j)) + (N:ℝ) * H^(p.toReal/2) := by
      rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ _ := add_le_add_right hcs' _

#print axioms weighted_rows
end
end RosWeighted
