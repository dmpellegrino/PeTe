import RosWeightedEndpointFits
open Finset
namespace RosWeighted
noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {K : Type} [RCLike K]

theorem endpoint_dual_attain (p : ℝ) (hp : 2 < p) (a : I → K) (S : Finset I)
    (hA : 0 < ∑ i ∈ S, ‖a i‖^(p/(p-1))) :
    ∃ x : I → K, (∀ i∉S, x i=0) ∧ endpointPower p x=1 ∧
      ‖∑ i, a i*x i‖ = (∑ i∈ S, ‖a i‖^(p/(p-1)))^((p-1)/p) := by
  classical
  let r := p/(p-1)
  let A := ∑ i ∈ S, ‖a i‖^r
  have hA0 : 0 < A := hA
  have hp0 : 0 < p := by linarith
  have hr1 : 0 < r-1 := by
    dsimp [r]
    apply sub_pos.mpr
    exact (lt_div_iff₀ (by linarith : 0 < p-1)).mpr (by linarith)
  let c := A^(1/p)
  have hc : 0 < c := Real.rpow_pos_of_pos hA0 _
  let x : I → K := fun i =>
    if i∈S then (star (a i) / ((‖a i‖:ℝ):K)) * ((‖a i‖^(r-1)/c:ℝ):K) else 0
  have hn (i : I) : ‖x i‖= if i∈S then ‖a i‖^(r-1)/c else 0 := by
    by_cases hi : i ∈ S
    · by_cases he : ‖a i‖=0
      · simp [x,hi,he,Real.zero_rpow hr1.ne']
      · have he0 : 0 < ‖a i‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm he)
        rw [if_pos hi]
        simp only [x,if_pos hi,norm_mul,norm_div,norm_star,RCLike.norm_ofReal,
          abs_of_nonneg (norm_nonneg _),abs_of_nonneg (div_nonneg (Real.rpow_nonneg (norm_nonneg _) _) hc.le)]
        rw [div_self he,one_mul]
    · simp [x,hi]
  have hxy (i : I) : a i*x i = if i∈S then ((‖a i‖^r/c:ℝ):K) else 0 := by
    by_cases hi : i∈ S
    · by_cases he : ‖a i‖=0
      · have he' := norm_eq_zero.mp he
        simp [x,hi,he',Real.zero_rpow (by linarith : r≠0)]
      · have he0 : 0 < ‖a i‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm he)
        have hstar : a i*star (a i)=((‖a i‖^2:ℝ):K) := by
          rw [mul_comm]
          simpa only [RCLike.ofReal_pow] using RCLike.conj_mul (a i)
        have hnormpow : ‖a i‖*‖a i‖^(r-1)=‖a i‖^r := by
          rw [mul_comm,← Real.rpow_add_one he]
          congr 1
          ring
        rw [if_pos hi]
        simp only [x,if_pos hi,← mul_assoc,← mul_div_assoc,hstar,← RCLike.ofReal_div,← RCLike.ofReal_mul]
        rw [show ‖a i‖^2/‖a i‖=‖a i‖ by field_simp <;> ring,hnormpow]
    · simp [x,hi]
  refine ⟨x,fun i hi=>by simp [x,hi],?_,?_⟩
  · unfold endpointPower
    simp_rw [hn]
    have hpoint (i : I) : (if i∈S then ‖a i‖^(r-1)/c else 0)^p =
        if i∈S then ‖a i‖^r/A else 0 := by
      by_cases hi : i∈S
      · rw [if_pos hi,if_pos hi,Real.div_rpow (Real.rpow_nonneg (norm_nonneg _) _) hc.le,
          ← Real.rpow_mul (norm_nonneg _),show (r-1)*p=r by dsimp only [r]; field_simp [show p-1 ≠ 0 by linarith] <;> ring]
        unfold c
        rw [← Real.rpow_mul hA0.le,show (1/p)*p=1 by field_simp,Real.rpow_one]
      · simp [hi,Real.zero_rpow hp0.ne']
    simp_rw [hpoint]
    rw [← sum_filter]
    have hS : (univ : Finset I).filter (fun i => i∈ S)=S := by ext i; simp
    rw [hS,← sum_div,div_self hA0.ne']
  · simp_rw [hxy]
    rw [← sum_filter]
    have hS : (univ : Finset I).filter (fun i => i∈ S)=S := by ext i; simp
    rw [hS,← RCLike.ofReal_sum,← sum_div]
    change ‖((A/c:ℝ):K)‖=A^((p-1)/p)
    rw [RCLike.norm_ofReal,abs_of_nonneg (div_nonneg hA0.le hc.le)]
    unfold c
    nth_rewrite 1 [← Real.rpow_one A]
    rw [← Real.rpow_sub hA0]
    congr 1
    field_simp [hp0.ne'] <;> ring

#print axioms endpoint_dual_attain
end
end RosWeighted
