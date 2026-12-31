import RosWeightedEndpointDual
open Finset
namespace RosWeighted
noncomputable section

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] {K : Type}
    [RCLike K] [InnerProductSpace ℝ K]

theorem endpointPower_smul (p c : ℝ) (x : I → K) :
    endpointPower p ((c:K) • x)=|c|^p*endpointPower p x := by
  unfold endpointPower
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  rw [Pi.smul_apply,smul_eq_mul,norm_mul,RCLike.norm_ofReal,Real.mul_rpow (abs_nonneg _) (norm_nonneg _)]

theorem endpointPower_eq_zero (p : ℝ) (hp : 0 < p) (x : I → K)
    (h : endpointPower p x =0) : x=0 := by
  funext i
  have h' : ‖x i‖^p ≤ 0 := h ▸ single_le_sum (fun i _ => Real.rpow_nonneg (norm_nonneg _) _) (mem_univ i)
  by_contra! he
  have hh := Real.rpow_pos_of_pos (norm_pos_iff.mpr he) p
  linarith

theorem endpoint_sparse_nonunit (p A : ℝ) (hp : 0 < p) (T : (I → K) →ₗ[K] (J → K))
    (S : Finset I) (hunit : ∀ x : I → K, (∀ i∉ S, x i=0) → endpointPower p x=1 →
      endpointPower p (T x) ≤ A)
    (x : I → K) (hsupp : ∀ i∉ S, x i=0) :
    endpointPower p (T x) ≤ A*endpointPower p x := by
  classical
  by_cases hx : endpointPower p x=0
  · rw [endpointPower_eq_zero p hp x hx,map_zero]
    unfold endpointPower
    simp [Real.zero_rpow hp.ne']
  · have hx0 : 0 < endpointPower p x := lt_of_le_of_ne (endpointPower_nonneg p x) (Ne.symm hx)
    let c := (endpointPower p x)^(-1/p)
    have hc : 0 < c := Real.rpow_pos_of_pos hx0 _
    have hsc : c^p=(endpointPower p x)⁻¹ := by
      unfold c
      rw [← Real.rpow_mul hx0.le,show (-1/p)*p=(-1:ℝ) by field_simp,Real.rpow_neg_one]
    have hnormalize : endpointPower p ((c:K) • x)=1 := by
      rw [endpointPower_smul,abs_of_pos hc,hsc,inv_mul_cancel₀ hx0.ne']
    have h := hunit ((c:K) • x) (fun i hi => by simp [hsupp i hi]) hnormalize
    rw [map_smul,endpointPower_smul,abs_of_pos hc,hsc,← div_eq_inv_mul] at h
    exact (div_le_iff₀ hx0).mp h

/-- Actual sparse upper estimate on arbitrary vectors on the small support. -/
theorem endpoint_actual_sparse_nonunit (p t m η : ℝ) (hp : 2 < p) (ht : 2 ≤ t)
    (hm : t^(p/2+2) ≤ m) (hn : (Fintype.card I:ℝ)=t*m)
    (hη : 0 ≤ η) (hη1 : η ≤ 1)
    (T : (I → K) →ₗ[K] (J → K))
    (hT : ∀ x, endpointXPower p (m^(-(1/2-1/p))) x ≤ endpointPower p (T x) ∧
      endpointPower p (T x) ≤ (2+η)*endpointXPower p (m^(-(1/2-1/p))) x)
    (S : Finset I) (hSs : (S.card:ℝ) ≤ t^2)
    (x : I → K) (hsupp : ∀ i∉ S, x i=0) :
    endpointPower p (T x) ≤ (1+η+3*((2:ℝ)^(p/2)/t^(p/2-1)))*endpointPower p x := by
  apply endpoint_sparse_nonunit p _ (by linarith) T S _ x hsupp
  intro y hy hy1
  exact (endpoint_actual_sparse_upper p t m η hp ht hm hn hη hη1 T hT S hSs y hy hy1).2

#print axioms endpointPower_smul
#print axioms endpoint_sparse_nonunit
#print axioms endpoint_actual_sparse_nonunit
end
end RosWeighted
