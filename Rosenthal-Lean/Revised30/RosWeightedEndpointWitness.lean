import RosWeightedEndpointTail
open Finset
namespace RosWeighted
noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {K : Type} [NormedField K]

def endpointXPower (p w : ℝ) (x : I → K) : ℝ :=
  max (endpointPower p x) (w^p*(∑ i, ‖x i‖^2)^(p/2))

theorem endpoint_disjoint_mass (p : ℝ) (hp : 0 < p) (x y : I → K)
    (h : ∀ i, x i=0 ∨ y i=0) :
    endpointPower p (x+y)=endpointPower p x+endpointPower p y ∧
    endpointPower p (x-y)=endpointPower p x+endpointPower p y := by
  unfold endpointPower
  rw [← sum_add_distrib]
  constructor <;> apply sum_congr rfl <;> intro i _ <;>
    rcases h i with h0|h0 <;>
    simp [Pi.add_apply,Pi.sub_apply,h0,Real.zero_rpow hp.ne']

/-- Hölder's inequality on a support of cardinality at most s. -/
theorem endpoint_sparse_euclidean (p s : ℝ) (hp : 2 < p) (hs : 0 ≤ s)
    (S : Finset I) (hSs : (S.card:ℝ) ≤ s)
    (x : I → K) (hsupp : ∀ i ∉ S, x i=0) (hx : endpointPower p x=1) :
    ∑ i, ‖x i‖^2 ≤ s^(1-2/p) := by
  have hp0 : 0 < p := by linarith
  let q := p/2
  let r := p/(p-2)
  have hqr : q.HolderConjugate r := by
    apply Real.holderConjugate_iff.mpr
    constructor
    · dsimp [q]; linarith
    · dsimp [q,r]
      field_simp [show p-2 ≠ 0 by linarith] <;> ring
  have he (u : ℝ) (hu : 0 ≤ u) : (u^2)^q=u^p := by
    rw [← Real.rpow_two,← Real.rpow_mul hu]
    congr 1
    dsimp [q]; ring
  have hpow : ∑ i ∈ S, ‖x i‖^p=1 := by
    unfold endpointPower at hx
    rw [← hx]
    apply sum_subset (subset_univ _)
    intro i _ hi
    rw [hsupp i hi,norm_zero,Real.zero_rpow hp0.ne']
  have hsum : (∑ i, ‖x i‖^2)=∑ i ∈ S, ‖x i‖^2 := by
    symm
    apply sum_subset (subset_univ _)
    intro i _ hi
    rw [hsupp i hi,norm_zero]
    norm_num
  have hh := Real.inner_le_Lp_mul_Lq_of_nonneg S hqr
    (f := fun i => ‖x i‖^2) (g := fun _ => (1:ℝ))
    (fun i _ => sq_nonneg ‖x i‖) (fun _ _ => by norm_num)
  simp only [mul_one,Real.one_rpow,sum_const,nsmul_eq_mul,mul_one] at hh
  simp_rw [he _ (norm_nonneg _)] at hh
  rw [hpow,Real.one_rpow,one_mul] at hh
  rw [hsum]
  apply hh.trans
  have hrr : 1/r = 1-2/p := by
    dsimp [r]
    field_simp [show p-2 ≠ 0 by linarith] <;> ring
  rw [hrr]
  exact Real.rpow_le_rpow (Nat.cast_nonneg _) hSs (by linarith [(div_lt_one hp0).mpr hp])


#print axioms endpoint_sparse_euclidean
#print axioms endpoint_disjoint_mass
end
end RosWeighted
