import RosWeightedUniformListed
open scoped ENNReal
open Finset
namespace RosWeighted
noncomputable section

theorem upper_budget_root (p A C E n k T : ℝ) (hp : 2 < p)
    (hn : 1 ≤ n) (hk : 0 ≤ k) (hT : 0 ≤ T) (hA : 0 ≤ A) (hC : 0 ≤ C) (hE : 0 ≤ E) :
    (max 1 (A*k^(p/2/(p-1))+C*T+E*n^(1/(p-1))))^(p-1) ≤
      (1+A+C+E)^(p-1)*(n+k^(p/2)+T^(p-1)) := by
  let R := n+k^(p/2)+T^(p-1)
  have hR : 1 ≤ R := by dsimp [R]; linarith [Real.rpow_nonneg hk (p/2),Real.rpow_nonneg hT (p-1)]
  have hR0 : 0 ≤ R := by linarith
  have hr : 0 < p-1 := by linarith
  have hroot : 1 ≤ R^(1/(p-1)) := Real.one_le_rpow hR (by positivity)
  have hn' : n^(1/(p-1)) ≤ R^(1/(p-1)) :=
    Real.rpow_le_rpow (by linarith) (by dsimp [R]; linarith [Real.rpow_nonneg hk (p/2),Real.rpow_nonneg hT (p-1)]) (by positivity)
  have hk' : k^(p/2/(p-1)) ≤ R^(1/(p-1)) := by
    have h := Real.rpow_le_rpow (Real.rpow_nonneg hk (p/2))
      (show k^(p/2) ≤ R by dsimp [R]; linarith [Real.rpow_nonneg hT (p-1)]) (show 0 ≤ 1/(p-1) by positivity)
    rw [← Real.rpow_mul hk,show p/2*(1/(p-1))=p/2/(p-1) by ring] at h
    exact h
  have hT' : T ≤ R^(1/(p-1)) := by
    have h := Real.rpow_le_rpow (Real.rpow_nonneg hT (p-1))
      (show T^(p-1) ≤ R by dsimp [R]; linarith [Real.rpow_nonneg hk (p/2)]) (show 0 ≤ 1/(p-1) by positivity)
    rw [← Real.rpow_mul hT,show (p-1)*(1/(p-1))=1 by field_simp,Real.rpow_one] at h
    exact h
  have hbound : max 1 (A*k^(p/2/(p-1))+C*T+E*n^(1/(p-1))) ≤ (1+A+C+E)*R^(1/(p-1)) := by
    apply max_le
    · nlinarith [mul_nonneg (show 0 ≤ A+C+E by linarith) (show 0 ≤ R^(1/(p-1)) by positivity)]
    · nlinarith [mul_le_mul_of_nonneg_left hk' hA,mul_le_mul_of_nonneg_left hT' hC,mul_le_mul_of_nonneg_left hn' hE]
  have hh := Real.rpow_le_rpow (by positivity : 0 ≤ max 1 (A*k^(p/2/(p-1))+C*T+E*n^(1/(p-1)))) hbound hr.le
  rw [Real.mul_rpow (by linarith : 0 ≤ 1+A+C+E) (Real.rpow_nonneg hR0 _),
    ← Real.rpow_mul hR0,show 1/(p-1)*(p-1)=1 by field_simp,Real.rpow_one] at hh
  exact hh

#print axioms upper_budget_root
end
end RosWeighted
