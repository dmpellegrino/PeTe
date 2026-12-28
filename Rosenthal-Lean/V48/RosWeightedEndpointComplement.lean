import RosWeightedEndpointWitness
open Finset
namespace RosWeighted
noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {K : Type} [RCLike K]

theorem endpoint_complement_moments (p w : ℝ) (hp : 2 < p) (hw : 0 < w)
    (S : Finset I) (hc : 0 < Sᶜ.card) :
    ∃ y : I → K, (∀ i ∈ S, y i=0) ∧
      w^2*(∑ i, ‖y i‖^2)=1 ∧
      endpointPower p y = w^(-p)*(Sᶜ.card:ℝ)^(1-p/2) := by
  classical
  let c := (Sᶜ.card:ℝ)
  have hc0 : 0 < c := by dsimp [c]; exact_mod_cast hc
  have hfilter : (univ : Finset I).filter (fun i => i∈ Sᶜ) = Sᶜ := by ext i; simp
  let r := (w*Real.sqrt c)⁻¹
  have hr : 0 < r := inv_pos.mpr (mul_pos hw (Real.sqrt_pos.mpr hc0))
  let y : I → K := fun i => if i∈S then 0 else (r:K)
  have hnorm (i : I) : ‖y i‖ = if i∈Sᶜ then r else 0 := by
    by_cases hi : i∈ S <;> simp [y,hi,abs_of_pos hr]
  have hsq : ∑ i, ‖y i‖^2 = c*r^2 := by
    simp_rw [hnorm]
    have hpoint (i : I) : (if i∈Sᶜ then r else 0)^2 = if i∈Sᶜ then r^2 else 0 := by
      split <;> simp
    simp_rw [hpoint]
    rw [← sum_filter,hfilter]
    simp [c,nsmul_eq_mul]
  have hpow : endpointPower p y = c*r^p := by
    unfold endpointPower
    simp_rw [hnorm]
    have hpoint (i : I) : (if i∈Sᶜ then r else 0)^p = if i∈Sᶜ then r^p else 0 := by
      split <;> simp [Real.zero_rpow (by linarith : p ≠ 0)]
    simp_rw [hpoint]
    rw [← sum_filter,hfilter]
    simp [c,nsmul_eq_mul]
  refine ⟨y,fun i hi => by simp [y,hi],?_,?_⟩
  · rw [hsq]
    dsimp [r]
    rw [inv_pow,mul_pow,Real.sq_sqrt hc0.le]
    field_simp [hw.ne',hc0.ne']
  · rw [hpow]
    dsimp [r]
    rw [Real.inv_rpow (mul_nonneg hw.le (Real.sqrt_nonneg _)),Real.mul_rpow hw.le (Real.sqrt_nonneg _),
      mul_inv,Real.sqrt_eq_rpow,← Real.rpow_mul hc0.le,show (1/2:ℝ)*p=p/2 by ring,
      ← Real.rpow_neg hw.le,← Real.rpow_neg hc0.le]
    rw [show c*(w^(-p)*c^(-(p/2)))=w^(-p)*(c*c^(-(p/2))) by ring,mul_comm c (c^(-(p/2))),← Real.rpow_add_one hc0.ne']
    congr 2
    ring

theorem endpoint_disjoint_square (x y : I → K) (h : ∀ i, x i=0 ∨ y i=0) :
    (∑ i, ‖(x+y) i‖^2)=(∑ i, ‖x i‖^2)+(∑ i, ‖y i‖^2) ∧
    (∑ i, ‖(x-y) i‖^2)=(∑ i, ‖x i‖^2)+(∑ i, ‖y i‖^2) := by
  have h' := endpoint_disjoint_mass 2 (by norm_num) x y h
  unfold endpointPower at h'
  simpa only [Real.rpow_two] using h'

theorem endpoint_weighted_quadratic (p w v : ℝ) (hw : 0 ≤ w) (hv : 0 ≤ v) :
    w^p*v^(p/2)=(w^2*v)^(p/2) := by
  rw [Real.mul_rpow (sq_nonneg w) hv,← Real.rpow_two w,← Real.rpow_mul hw,show (2:ℝ)*(p/2)=p by ring]

/-- Existence and exact estimate of the complementary unit witness.
The parameters c0 and e0 are the upper bounds on the complement p-moment
and on the sparse vector's weighted square norm respectively. -/
theorem endpoint_complement_witness (p w s c0 e0 : ℝ) (hp : 2 < p) (hw : 0 < w)
    (S : Finset I) (hc : 0 < Sᶜ.card) (hs : 0 ≤ s) (hSs : (S.card:ℝ) ≤ s)
    (he0 : 0 ≤ e0) (he01 : e0 ≤ 1) (hc01 : c0 ≤ 1)
    (hpow : w^2*s^(1-2/p) ≤ e0)
    (hc0 : w^(-p)*(Sᶜ.card:ℝ)^(1-p/2) ≤ c0)
    (x : I → K) (hsupp : ∀ i∉ S, x i=0) (hx : endpointPower p x=1) :
    ∃ y : I → K, endpointXPower p w x=1 ∧ endpointXPower p w y=1 ∧
      endpointXPower p w (x+y) ≤ max (1+c0) ((1+e0)^(p/2)) ∧
      endpointXPower p w (x-y) ≤ max (1+c0) ((1+e0)^(p/2)) := by
  obtain ⟨y, hyS, hy2, hyp⟩ := endpoint_complement_moments (K:=K) p w hp hw S hc
  have hdis (i : I) : x i=0 ∨ y i=0 := by
    by_cases hi : i∈ S
    · exact Or.inr (hyS i hi)
    · exact Or.inl (hsupp i hi)
  obtain ⟨hplus,hminus⟩ := endpoint_disjoint_mass p (by linarith) x y hdis
  obtain ⟨hplus2,hminus2⟩ := endpoint_disjoint_square x y hdis
  have hx2 := (mul_le_mul_of_nonneg_left (endpoint_sparse_euclidean p s hp hs S hSs x hsupp hx) (sq_nonneg w)).trans hpow
  have hx20 : 0 ≤ w^2*(∑ i, ‖x i‖^2) := mul_nonneg (sq_nonneg w) (sum_nonneg fun i _ => sq_nonneg _)
  have hx2p : (w^2*(∑ i, ‖x i‖^2))^(p/2) ≤ 1 := by
    have h := Real.rpow_le_rpow hx20 (hx2.trans he01) (show 0 ≤ p/2 by linarith)
    simpa only [Real.one_rpow] using h
  have hyy : endpointPower p y ≤ c0 := hyp.le.trans hc0
  let A := max (1+c0) ((1+e0)^(p/2))
  refine ⟨y,?_,?_,?_,?_⟩
  · unfold endpointXPower
    rw [hx,endpoint_weighted_quadratic p w _ hw.le (sum_nonneg fun i _ => sq_nonneg _),max_eq_left hx2p]
  · unfold endpointXPower
    rw [endpoint_weighted_quadratic p w _ hw.le (sum_nonneg fun i _ => sq_nonneg _),hy2,Real.one_rpow,max_eq_right (hyy.trans hc01)]
  · unfold endpointXPower
    rw [hplus,hx,endpoint_weighted_quadratic p w _ hw.le (sum_nonneg fun i _ => sq_nonneg _),hplus2,mul_add,hy2]
    apply max_le
    · exact (add_le_add_left hyy 1).trans (le_max_left _ _)
    · exact (Real.rpow_le_rpow (by positivity) (by linarith : w^2*(∑ i, ‖x i‖^2)+1 ≤ 1+e0)
        (by linarith : 0 ≤ p/2)).trans (le_max_right _ _)
  · unfold endpointXPower
    rw [hminus,hx,endpoint_weighted_quadratic p w _ hw.le (sum_nonneg fun i _ => sq_nonneg _),hminus2,mul_add,hy2]
    apply max_le
    · exact (add_le_add_left hyy 1).trans (le_max_left _ _)
    · exact (Real.rpow_le_rpow (by positivity) (by linarith : w^2*(∑ i, ‖x i‖^2)+1 ≤ 1+e0)
        (by linarith : 0 ≤ p/2)).trans (le_max_right _ _)

#print axioms endpoint_complement_moments
#print axioms endpoint_complement_witness
end
end RosWeighted
