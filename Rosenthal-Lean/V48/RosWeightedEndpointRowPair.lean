import RosWeightedEndpointHomogeneous
open Finset
namespace RosWeighted
noncomputable section
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] {K : Type}
  [RCLike K] [InnerProductSpace ℝ K]

def endpointRow (T : (I → K) →ₗ[K] (J → K)) (j : J) (i : I) : K :=
    T (Pi.single i 1) j

theorem endpoint_row_identity (T : (I → K) →ₗ[K] (J → K)) (j : J) (x : I → K) :
    T x j = ∑ i, endpointRow T j i*x i := by
  have he : x = ∑ i, x i • (Pi.single i 1 : I → K) := by
    funext a
    simp [sum_apply, Pi.single_apply]
  conv => lhs; rw [he]
  simp [endpointRow,map_sum,sum_apply,mul_comm]

theorem endpoint_row_pair_defect (p A : ℝ) (hp : 2 < p) (hA : 0 ≤ A)
    (T : (I → K) →ₗ[K] (J → K)) (j : J)
    (S U : Finset I) (hdis : Disjoint S U)
    (hl : ∀ x : I → K, endpointPower p x ≤ endpointPower p (T x))
    (hu : ∀ x : I → K, (∀ i∉ S∪U, x i=0) → endpointPower p (T x) ≤ (1+A)*endpointPower p x) :
    (2^(p/2)-2)*min ((∑ i ∈ S, ‖endpointRow T j i‖^(p/(p-1)))^(p-1))
      ((∑ i ∈ U, ‖endpointRow T j i‖^(p/(p-1)))^(p-1)) ≤ 2*A := by
  classical
  let a := endpointRow T j
  let r := p/(p-1)
  let s := ∑ i∈ S, ‖a i‖^r
  let u := ∑ i∈ U, ‖a i‖^r
  have hs : 0 ≤ s := sum_nonneg fun i _ => Real.rpow_nonneg (norm_nonneg _) _
  have hu0 : 0 ≤ u := sum_nonneg fun i _ => Real.rpow_nonneg (norm_nonneg _) _
  have hp1 : 0 < p-1 := by linarith
  change (2^(p/2)-2)*min (s^(p-1)) (u^(p-1)) ≤ 2*A
  by_cases hsz : s=0
  · simp [hsz,Real.zero_rpow hp1.ne',min_eq_left (Real.rpow_nonneg hu0 _),hA]
  by_cases huz : u=0
  · simp [huz,Real.zero_rpow hp1.ne',min_eq_right (Real.rpow_nonneg hs _),hA]
  have hs0 : 0 < s := lt_of_le_of_ne hs (Ne.symm hsz)
  have hu1 : 0 < u := lt_of_le_of_ne hu0 (Ne.symm huz)
  obtain ⟨x,hxs,hx1,hxrow⟩ := endpoint_dual_attain p hp a S hs0
  obtain ⟨y,hyu,hy1,hyrow⟩ := endpoint_dual_attain p hp a U hu1
  have hxy (i : I) : x i=0 ∨ y i=0 := by
    by_cases hi : i∈ S
    · exact Or.inr (hyu i (fun hui => (Finset.disjoint_left.mp hdis) hi hui))
    · exact Or.inl (hxs i hi)
  obtain ⟨hplus,hminus⟩ := endpoint_disjoint_mass p (by linarith) x y hxy
  have hplusT : endpointPower p (T x+T y) ≤ 2*(1+A) := by
    rw [← map_add]
    have h := hu (x+y) (fun i hi => by
      rw [Pi.add_apply,hxs i (fun his => hi (mem_union_left _ his)),hyu i (fun hiu => hi (mem_union_right _ hiu)),add_zero])
    rw [hplus,hx1,hy1] at h
    linarith
  have hminusT : endpointPower p (T x-T y) ≤ 2*(1+A) := by
    rw [← map_sub]
    have h := hu (x-y) (fun i hi => by
      rw [Pi.sub_apply,hxs i (fun his => hi (mem_union_left _ his)),hyu i (fun hiu => hi (mem_union_right _ hiu)),sub_zero])
    rw [hminus,hx1,hy1] at h
    linarith
  have h := endpoint_coordinate_defect p A hp (T x) (T y) j
    (hx1.symm.trans_le (hl x)) (hy1.symm.trans_le (hl y)) hplusT hminusT
  rw [endpoint_row_identity T j x,endpoint_row_identity T j y] at h
  change ‖∑ i, endpointRow T j i * x i‖ = s^((p-1)/p) at hxrow
  change ‖∑ i, endpointRow T j i * y i‖ = u^((p-1)/p) at hyrow
  rw [hxrow,hyrow,← Real.rpow_mul hs,← Real.rpow_mul hu0,show ((p-1)/p)*p=p-1 by field_simp] at h
  exact h

#print axioms endpoint_row_pair_defect
end
end RosWeighted
