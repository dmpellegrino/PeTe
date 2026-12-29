import Qudit_V10_Lemma31_Norm
open scoped BigOperators InnerProductSpace InnerProduct
namespace QuditJoint
open Classical QuditLemma61 QuditAmplification QuditPiConj QuditLemma31.Norm
noncomputable section
local notation "L(" I ")" => Sum2 I ℂ
local notation "Op(" I ")" => (L(I) →L[ℂ] L(I))
variable {κ ν : Type} [Fintype κ] [Nonempty κ] [Fintype ν]
set_option maxHeartbeats 800000

theorem simultaneous (X : ν → Op(κ)) (A : ν → Op(ν → κ))
    (hX : ∀ v, (X v)† = X v)
    (hA : ∀ v x y, A v (e y) x = ∏ w, (if w=v then X v else 1) (e (y w)) (x w)) :
    ∃ (U : L(ν → κ) ≃ₗᵢ[ℂ] L(ν → Fin (Fintype.card κ)))
      (b : ν → Fin (Fintype.card κ) → ℝ),
      (∀ v i, |b v i| ≤ ‖X v‖) ∧
      ∀ v y, unitaryConj U (A v) (e y) = (b v (y v) : ℂ) • e y := by
  choose W b hw _ using fun v => diag_exists (X v) (hX v)
  let K := Fin (Fintype.card κ)
  obtain ⟨U,hu⟩ := QuditPiIso.piIso_exists κ K ν W
  refine ⟨U,b,?_,?_⟩
  · intro v i
    have h := (X v).le_opNorm ((W v).symm (e i))
    rw [← (W v).norm_map (X v _),hw,norm_smul,Complex.norm_real,Real.norm_eq_abs,
      LinearIsometryEquiv.norm_map,norm_e,mul_one,mul_one] at h
    exact h
  intro v y
  ext x
  have hh := piIso_conj_factorized U W (A v) (fun w => if w=v then X v else 1)
    (by intro i j; simpa only [inner_e] using hu j i)
    (by intro i j; simp only [inner_e]; exact hA v i j) x y
  simp only [inner_e] at hh
  rw [hh]
  have term (i : ν) :
      unitaryConj (W i) (if i=v then X v else 1) (e (y i)) (x i) =
      (if i=v then (b v (y v) : ℂ) else 1) * e (y i) (x i) := by
    by_cases hi : i = v
    · subst i
      simp only [if_pos rfl]
      change W v (X v ((W v).symm (e (y v)))) (x v) = _
      rw [hw]
      rfl
    · simp only [if_neg hi,one_mul]
      change W i ((W i).symm (e (y i))) (x i) = _
      rw [LinearIsometryEquiv.apply_symm_apply]
  rw [Finset.prod_congr rfl (fun i _ => term i)]
  rw [Finset.prod_mul_distrib,Finset.prod_ite_eq',if_pos (Finset.mem_univ v)]
  change _ = (b v (y v) : ℂ) * e y x
  congr 1
  by_cases h : x = y
  · subst x; simp [e,lp.single_apply]
  · obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [e,lp.single_apply,hi,Ne.symm hi])]
    simp [e,lp.single_apply,h,Ne.symm h]

#print axioms simultaneous

open QuditTensorTwo QuditTensorIsometry QuditPiIso
variable {I J R : Type} [Fintype I] [Fintype J] [Fintype R]

theorem diagonal_apply (B : Op(J)) (b : J → ℝ)
    (hb : ∀ j, B (e j) = (b j : ℂ) • e j) (x : L(J)) (j : J) :
    B x j = (b j : ℂ) * x j := by
  conv_lhs => rw [finite_basis_sum x]
  simp only [map_sum,map_smul,hb,lp.coeFn_sum,Finset.sum_apply,lp.coeFn_smul,
    Pi.smul_apply,smul_eq_mul]
  rw [Finset.sum_eq_single j]
  · simp [e,lp.single_apply,mul_comm]
  · intro a _ h
    simp [e,lp.single_apply,h,ne_comm]
  · simp

def change (U : L(I) ≃ₗᵢ[ℂ] L(J)) : L(I × R) ≃ₗᵢ[ℂ] Sum2 J (L(R)) :=
  (tensor₂Iso U (LinearIsometryEquiv.refl ℂ L(R))).trans fubini

omit [Fintype I] [Fintype J] [Fintype R] in
theorem change_pure (U : L(I) ≃ₗᵢ[ℂ] L(J)) (x : L(I)) (y : L(R)) (j : J) :
    change U (pure x y) j = U x j • y := by
  change row (tensor₂ (isoCLM U) (isoCLM (LinearIsometryEquiv.refl ℂ L(R))) (pure x y)) j = _
  rw [tensor₂_pure,row_pure]
  rfl

theorem block_action (U : L(I) ≃ₗᵢ[ℂ] L(J)) (A : Op(I)) (b : J → ℝ)
    (hb : ∀ j, unitaryConj U A (e j) = (b j : ℂ) • e j)
    (P : Op(R)) (x : L(I × R)) (j : J) :
    change U (tensor₂ A P x) j = (b j : ℂ) • P (change U x j) := by
  rw [finite_basis_sum x]
  simp only [map_sum,map_smul,lp.coeFn_sum,Finset.sum_apply,lp.coeFn_smul,Pi.smul_apply,
    Finset.smul_sum]
  apply Finset.sum_congr rfl
  rintro ⟨i,r⟩ _
  have he := diagonal_apply _ _ hb (U (e i)) j
  change U (A (U.symm (U (e i)))) j = _ at he
  rw [U.symm_apply_apply] at he
  rw [← pure_basis i r,tensor₂_pure,change_pure,change_pure,he,map_smul]
  simp only [smul_smul]
  ring_nf

#print axioms block_action
end
end QuditJoint
namespace QuditJointAux
open QuditAmplification
variable {I J H : Type*} [Fintype I] [Fintype J]
  [NormedAddCommGroup H] [NormedSpace ℂ H]
theorem blocks_le (f g : Sum2 J H) {C : ℝ} (hc : 0 ≤ C)
    (hb : ∀ j, ‖g j‖ ≤ C * ‖f j‖) : ‖g‖ ≤ C * ‖f‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,norm_sq_tsum,norm_sq_tsum,tsum_fintype,tsum_fintype,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (hb j) 2

theorem energy_le (t : I → J → ℝ) (b : I → ℝ) {D : ℝ} (hd : 0 ≤ D)
    (hb : ∀ i, |b i| ≤ D * Real.sqrt (∑ j, t i j ^ 2)) :
    Real.sqrt (∑ i, b i ^ 2) ≤ D * Real.sqrt (∑ i, ∑ j, t i j ^ 2) := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  rw [mul_pow,Real.sq_sqrt (by positivity),Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have h := pow_le_pow_left₀ (abs_nonneg _) (hb i) 2
  rwa [sq_abs,mul_pow,Real.sq_sqrt (by positivity)] at h

end QuditJointAux
open scoped BigOperators InnerProductSpace InnerProduct
namespace QuditJoint
open Classical QuditLemma61 QuditAmplification QuditPiConj QuditLemma31.Norm
noncomputable section
local notation "L(" I ")" => Sum2 I ℂ
local notation "Op(" I ")" => (L(I) →L[ℂ] L(I))
variable {κ ν : Type} [Fintype κ] [Nonempty κ] [Fintype ν]
set_option maxHeartbeats 800000
open QuditJointAux QuditTensorTwo
variable {R J : Type} [Fintype R] [Fintype J]
theorem tensor_step (X : ν → Op(κ)) (A : ν → Op(ν → κ))
    (hX : ∀ v, (X v)† = X v)
    (hA : ∀ v x y, A v (e y) x = ∏ w, (if w=v then X v else 1) (e (y w)) (x w))
    {D : ℝ} (hd : 0 ≤ D) (d : ℕ) (P : ν → Op(R))
    (hp : ∀ c : ν → ℝ, ‖∑ i, c i • P i‖ ≤ D^d * Real.sqrt (∑ i, c i ^ 2))
    (t : ν → J → ℝ) (hl : ∀ i, ‖X i‖ ≤ D * Real.sqrt (∑ j, t i j ^ 2)) :
    ‖∑ i, tensor₂ (A i) (P i)‖ ≤ D^(d+1) * Real.sqrt (∑ i, ∑ j, t i j ^ 2) := by
  obtain ⟨U,b,hb,he⟩ := simultaneous X A hX hA
  let V : L((ν → κ) × R) ≃ₗᵢ[ℂ] Sum2 (ν → Fin (Fintype.card κ)) (L(R)) := change U
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  rw [← V.norm_map ((∑ i, tensor₂ (A i) (P i)) x),← V.norm_map x]
  apply blocks_le _ _ (by positivity)
  intro w
  let c := fun i => b i (w i)
  have hc := energy_le t c hd (fun i => (hb i (w i)).trans (hl i))
  have eq : V ((∑ i, tensor₂ (A i) (P i)) x) w = (∑ i, c i • P i) (V x w) := by
    simp only [ContinuousLinearMap.sum_apply,map_sum,lp.coeFn_sum,Finset.sum_apply,
      ContinuousLinearMap.smul_apply]
    apply Finset.sum_congr rfl
    intro i _
    rw [show c i • P i (V x w) = (c i : ℂ) • P i (V x w) by rw [Complex.coe_smul]]
    exact block_action U (A i) (fun z => b i (z i)) (he i) (P i) x w
  rw [eq]
  apply ((∑ i, c i • P i).le_opNorm (V x w)).trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  rw [pow_succ,mul_assoc]
  exact (hp c).trans (mul_le_mul_of_nonneg_left hc (pow_nonneg hd d))

#print axioms tensor_step
end
end QuditJoint
