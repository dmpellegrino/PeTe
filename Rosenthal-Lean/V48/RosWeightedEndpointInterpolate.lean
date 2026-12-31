import RosWeightedEndpointRowPair
open Finset
namespace RosWeighted
noncomputable section
variable {I : Type}

theorem endpoint_middle_interpolation (p H C : ℝ) (hp : 2 < p) (hH : 0 ≤ H) (hC : 0 ≤ C)
    (a : I → ℝ) (S : Finset I) (ha : ∀ i∈S, 0 ≤ a i)
    (hdual : (∑ i∈S, (a i)^(p/(p-1)))^(p-1) ≤ C*H) :
    (∑ i∈S, (a i)^2)^(p/2) ≤ (C*H)^(1/2:ℝ)*(∑ i∈S, (a i)^p)^(1/2:ℝ) := by
  let r := p/(p-1)
  have hr : 0 < r := by dsimp [r]; exact div_pos (by linarith) (by linarith)
  have hpr : p.HolderConjugate r := by
    apply Real.holderConjugate_iff.mpr
    exact ⟨by linarith,by dsimp [r]; field_simp [show p-1≠0 by linarith] <;> ring⟩
  have h := Real.inner_le_Lp_mul_Lq_of_nonneg S hpr ha ha
  simp only [← pow_two] at h
  have hp0 : 0 ≤ p/2 := by linarith
  have hsum : 0 ≤ ∑ i∈ S, (a i)^2 := sum_nonneg fun i _ => sq_nonneg _
  have hP : 0 ≤ ∑ i∈ S, (a i)^p := sum_nonneg fun i hi => Real.rpow_nonneg (ha i hi) _
  have hR : 0 ≤ ∑ i∈ S, (a i)^r := sum_nonneg fun i hi => Real.rpow_nonneg (ha i hi) _
  have hh := Real.rpow_le_rpow hsum h hp0
  rw [Real.mul_rpow (Real.rpow_nonneg hP _) (Real.rpow_nonneg hR _),← Real.rpow_mul hP,← Real.rpow_mul hR,
    show (1/p)*(p/2)=1/2 by field_simp,
    show (1/r)*(p/2)=(p-1)/2 by dsimp [r]; field_simp [show p-1≠0 by linarith] <;> ring] at hh
  have hbound := Real.rpow_le_rpow (Real.rpow_nonneg hR _) hdual (by norm_num : (0:ℝ)≤1/2)
  rw [← Real.rpow_mul hR,show (p-1)*(1/2)=(p-1)/2 by ring] at hbound
  exact hh.trans (by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right hbound (Real.rpow_nonneg hP _))

#print axioms endpoint_middle_interpolation
end
end RosWeighted
