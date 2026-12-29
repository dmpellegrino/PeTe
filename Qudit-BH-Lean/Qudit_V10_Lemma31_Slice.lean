/- Operator slicing on a tensor product, with the exact operator-norm constant. -/
import Qudit_V10_TensorIsometry
import Qudit_V10_Lemma23
import Qudit_V10_Lemma31_HS

open scoped BigOperators InnerProductSpace
namespace QuditLemma31.Slice
noncomputable section
open Classical QuditLemma61 QuditAmplification QuditTensorTwo QuditTensorIsometry
local notation "H(" I ")" => Sum2 I ℂ
local notation "Op(" I ")" => (H(I) →L[ℂ] H(I))
set_option maxHeartbeats 1000000
variable {I J : Type*} [Fintype I] [Fintype J]

theorem pure_norm (x : H(I)) (y : H(J)) : ‖pure x y‖ = ‖x‖*‖y‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
  rw [norm_sq_tsum,tsum_fintype,Fintype.sum_prod_type,mul_pow,norm_sq_tsum,tsum_fintype,
    norm_sq_tsum,tsum_fintype,Finset.sum_mul]
  simp [pure_apply,norm_mul,mul_pow,Finset.mul_sum]

theorem pure_inner (x x' : H(I)) (y y' : H(J)) :
    ⟪pure x y,pure x' y'⟫_ℂ = ⟪x,x'⟫_ℂ * ⟪y,y'⟫_ℂ := by
  simp only [lp.inner_eq_tsum,tsum_fintype,Fintype.sum_prod_type,pure_apply,
    RCLike.inner_apply,map_mul]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  ring

/-- Embedding x ↦ x⊗ξ, with exact norm scaling. -/
def embed (ξ : H(J)) : H(I) →L[ℂ] H(I×J) :=
  LinearMap.mkContinuous
    { toFun := fun x => pure x ξ
      map_add' := by
        intro x y
        ext ⟨i,j⟩
        simp [pure_apply,lp.coeFn_add,add_mul]
      map_smul' := by
        intro r x
        ext ⟨i,j⟩
        simp [pure_apply,lp.coeFn_smul,mul_assoc] }
    ‖ξ‖ (fun x => by change ‖pure x ξ‖ ≤ ‖ξ‖*‖x‖; rw [pure_norm,mul_comm])

@[simp] theorem embed_apply (ξ:H(J)) (x:H(I)) : embed ξ x = pure x ξ := rfl

theorem embed_norm_le (ξ : H(J)) : ‖embed (I:=I) ξ‖ ≤ ‖ξ‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  rw [embed_apply,pure_norm,mul_comm]

/-- The actual operator (I⊗η*) F (I⊗ξ). -/
def slice (F : Op(I×J)) (ξ η : H(J)) : Op(I) :=
  (embed η).adjoint.comp (F.comp (embed ξ))

theorem slice_inner (F : Op(I×J)) (ξ η : H(J)) (x y : H(I)) :
    ⟪y,slice F ξ η x⟫_ℂ = ⟪pure y η,F (pure x ξ)⟫_ℂ := by
  rw [slice,ContinuousLinearMap.comp_apply,ContinuousLinearMap.adjoint_inner_right]
  rfl

theorem slice_norm (F : Op(I×J)) (ξ η : H(J)) :
    ‖slice F ξ η‖ ≤ ‖η‖*‖F‖*‖ξ‖ := by
  calc
    _ ≤ ‖(embed (I:=I) η).adjoint‖ * ‖F.comp (embed ξ)‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖η‖ * (‖F‖*‖ξ‖) := by
      rw [ContinuousLinearMap.adjoint.norm_map]
      gcongr
      · exact embed_norm_le η
      · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_left (embed_norm_le ξ) (norm_nonneg _))
    _ = _ := by ring

theorem slice_tensor (T : Op(I)) (S : Op(J)) (ξ η : H(J)) :
    slice (tensor₂ T S) ξ η = ⟪η,S ξ⟫_ℂ • T := by
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_left ℂ
  intro y
  rw [slice_inner,tensor₂_pure,pure_inner,ContinuousLinearMap.smul_apply,inner_smul_right,mul_comm]

theorem slice_sum {α : Type*} (s : Finset α) (T : α→Op(I×J)) (ξ η : H(J)) :
    slice (∑ i∈s,T i) ξ η = ∑ i∈s,slice (T i) ξ η := by
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_left ℂ
  intro y
  simp only [slice_inner,ContinuousLinearMap.sum_apply,inner_sum]

/-- The signed vector has the precise Euclidean norm √K. -/
def signVec (ε : I→Bool) : H(I) :=
  ⟨fun i => (QuditLemma23.sgn (ε i) : ℂ),memℓp_gen Summable.of_finite⟩

@[simp] theorem signVec_apply (ε:I→Bool) (i:I) :
    signVec ε i = (QuditLemma23.sgn (ε i):ℂ) := rfl

theorem signVec_norm (ε:I→Bool) : ‖signVec ε‖ = Real.sqrt (Fintype.card I : ℝ) := by
  apply (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
  rw [norm_sq_tsum,tsum_fintype,Real.sq_sqrt (by positivity)]
  have h (i:I) : ‖signVec ε i‖^2=1 := by cases he : ε i <;> simp [he,QuditLemma23.sgn]
  simp only [h,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]

/-- Testing an operator against all x,y with a product-of-norms bound
controls its operator norm, without a nonzero-dimension assumption. -/
theorem opNorm_le_of_forms (T : Op(I)) (C:ℝ) (hC:0≤C)
    (h : ∀ x y, ‖⟪y,T x⟫_ℂ‖ ≤ C*‖y‖*‖x‖) : ‖T‖ ≤ C := by
  apply ContinuousLinearMap.opNorm_le_bound _ hC
  intro x
  by_cases hx : ‖T x‖=0
  · rw [hx]; positivity
  have hh := h x (T x)
  rw [inner_self_eq_norm_sq_to_K] at hh
  rw [norm_pow] at hh
  change ‖((‖T x‖:ℝ):ℂ)‖^2 ≤ C*‖T x‖*‖x‖ at hh
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)] at hh
  apply le_of_mul_le_mul_left _ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hx))
  nlinarith only [hh]

#print axioms slice_tensor
#print axioms slice_norm
#print axioms signVec_norm
section Block
open QuditLemma31.HS QuditLocalHS QuditMatrixLeft
variable {κ ν : Type*} [Fintype κ] [Nonempty κ] [Fintype ν]

/-- The same reduced operator as the HS lower-bound module, expanded in
the site coefficients. -/
def reduced (Z : ν→κ→κ→Op(J)) (eps del : (ν×κ)→Bool) : Op(J) :=
  ∑ v, ∑ p, ∑ q, (scale κ * ((QuditLemma23.sgn (eps (v,p)) *
      QuditLemma23.sgn (del (v,q)) : ℝ) : ℂ)) • Z v p q

/-- Scalar evaluation of all remaining factors yields the local matrix at
one active site. -/
def localSlice (Z : κ→κ→Op(J)) (ξ η : H(J)) : Op(κ) :=
  ∑ p,∑ q, ⟪η,Z p q ξ⟫_ℂ • unit p q

theorem trace_sum {α : Type*} (s:Finset α) (T:α→Op(κ)) :
    normalizedTrace (∑ i∈s,T i) = ∑ i∈s,normalizedTrace (T i) := by
  simp only [normalizedTrace,ContinuousLinearMap.sum_apply,lp.coeFn_sum,Finset.sum_apply]
  rw [Finset.sum_comm,Finset.mul_sum]

theorem trace_smul (c:ℂ) (T:Op(κ)) :
    normalizedTrace (c • T) = c * normalizedTrace T := by
  simp only [normalizedTrace,ContinuousLinearMap.smul_apply,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul]
  rw [← Finset.mul_sum]
  ring

theorem localSlice_trace (Z : κ→κ→Op(J)) (hZ : ∑ p,Z p p = 0) (ξ η : H(J)) :
    normalizedTrace (localSlice Z ξ η) = 0 := by
  simp only [localSlice,trace_sum,trace_smul,unit_trace]
  have h (p:κ) : (∑ q, ⟪η,Z p q ξ⟫_ℂ * (if p=q then 1/(Fintype.card κ:ℂ) else 0)) =
      ⟪η,Z p p ξ⟫_ℂ * (1/(Fintype.card κ:ℂ)) := by
    rw [Finset.sum_eq_single p]
    · simp
    · intro b hb hne
      simp [hne.symm]
    · simp
  simp_rw [h,← Finset.sum_mul,← inner_sum,← ContinuousLinearMap.sum_apply,hZ]
  simp

theorem site_entry (v:ν) (T:Op(κ)) (x y:ν→κ) :
    site v T (e y) x = T (e (y v)) (x v) *
      ∏ w∈(Finset.univ : Finset ν).erase v,e (y w) (x w) := by
  rw [site_coord,← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ v),if_pos rfl]
  congr 1
  apply Finset.prod_congr rfl
  intro w hw
  simp [Finset.ne_of_mem_erase hw]

theorem site_sum {α : Type*} (s:Finset α) (v:ν) (T:α→Op(κ)) :
    site v (∑ i∈s,T i) = ∑ i∈s,site v (T i) := by
  apply clm_ext_e
  intro y
  ext x
  simp only [site_entry,ContinuousLinearMap.sum_apply,lp.coeFn_sum,Finset.sum_apply,Finset.sum_mul]

theorem site_smul (v:ν) (c:ℂ) (T:Op(κ)) : site v (c • T) = c • site v T := by
  apply clm_ext_e
  intro y
  ext x
  simp [site_entry,ContinuousLinearMap.smul_apply,lp.coeFn_smul,mul_assoc]

theorem slice_block_sum (Z : ν→κ→κ→Op(J)) (ξ η:H(J)) :
    slice (∑ v,block v (Z v)) ξ η = ∑ v,site v (localSlice (Z v) ξ η) := by
  simp only [slice_sum,block,localSlice,site_sum,site_smul,slice_tensor]

theorem inner_signVec_unit (ε δ:κ→Bool) (p q:κ) :
    ⟪signVec ε,unit p q (signVec δ)⟫_ℂ =
      ((QuditLemma23.sgn (ε p) * QuditLemma23.sgn (δ q):ℝ):ℂ) := by
  have h : ⟪signVec ε,e p⟫_ℂ = (QuditLemma23.sgn (ε p):ℂ) := by
    rw [← inner_conj_symm,inner_e,signVec_apply]
    simp
  rw [unit,ContinuousLinearMap.smulRight_apply]
  change ⟪signVec ε,⟪e q,signVec δ⟫_ℂ • e p⟫_ℂ = _
  rw [inner_smul_right,inner_e,signVec_apply,h]
  push_cast
  ring

theorem reduced_inner_eq (Z : ν→κ→κ→Op(J)) (eps del:(ν×κ)→Bool) (ξ η:H(J)) :
    ⟪η,reduced Z eps del ξ⟫_ℂ =
      scale κ * ∑ v,⟪signVec (fun p=>eps (v,p)),
        localSlice (Z v) ξ η (signVec (fun q=>del (v,q)))⟫_ℂ := by
  simp only [reduced,localSlice,ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smul_apply,inner_sum,inner_smul_right,inner_signVec_unit]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v hv
  apply Finset.sum_congr rfl
  intro p hp
  apply Finset.sum_congr rfl
  intro q hq
  ring

theorem sign_form_bound (X:Op(κ)) (ε δ:κ→Bool) :
    ‖⟪signVec ε,X (signVec δ)⟫_ℂ‖ ≤ (Fintype.card κ : ℝ)*‖X‖ := by
  calc
    _ ≤ ‖signVec ε‖ * ‖X (signVec δ)‖ := norm_inner_le_norm _ _
    _ ≤ ‖signVec ε‖ * (‖X‖ * ‖signVec δ‖) :=
      mul_le_mul_of_nonneg_left (X.le_opNorm _) (norm_nonneg _)
    _ = _ := by
      rw [signVec_norm,signVec_norm]
      calc
        _ = (Real.sqrt (Fintype.card κ : ℝ))^2 * ‖X‖ := by ring
        _ = _ := by rw [Real.sq_sqrt (by positivity)]

theorem scale_card (κ:Type*) [Fintype κ] [Nonempty κ] :
    ‖scale κ‖ * (Fintype.card κ : ℝ) = Real.sqrt (Fintype.card κ : ℝ) := by
  have hpos : 0 < Real.sqrt (Fintype.card κ : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast Fintype.card_pos)
  unfold scale
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hpos.le)]
  rw [← Real.sq_sqrt (by positivity : 0≤(Fintype.card κ:ℝ))]
  field_simp [ne_of_gt hpos]

/-- The operator estimate in Lemma 3.1, using the one-site traceless
inequality. The sliced matrices are proved traceless and the slice's
operator norm is controlled for arbitrary vectors. -/
theorem operator_bound (Z : ν→κ→κ→Op(J)) (hZ : ∀ v,∑ p,Z v p p=0)
    (eps del:(ν×κ)→Bool)
    (oneSite : ∀ X : ν→Op(κ), (∀ v,normalizedTrace (X v)=0) →
      (∑ v,‖X v‖) ≤ 4*‖∑ v,site v (X v)‖) :
    ‖reduced Z eps del‖ ≤ 4*Real.sqrt (Fintype.card κ:ℝ)*‖∑ v,block v (Z v)‖ := by
  apply opNorm_le_of_forms _ _ (by positivity)
  intro ξ η
  let X := fun v => localSlice (Z v) ξ η
  let F := ∑ v,block v (Z v)
  have hsum := oneSite X (fun v=>localSlice_trace (Z v) (hZ v) ξ η)
  have hslice : ‖∑ v,site v (X v)‖ ≤ ‖η‖*‖F‖*‖ξ‖ := by
    rw [← slice_block_sum Z ξ η]
    exact slice_norm F ξ η
  rw [reduced_inner_eq,norm_mul]
  calc
    _ ≤ ‖scale κ‖ * ∑ v, ‖⟪signVec (fun p=>eps (v,p)),
        X v (signVec (fun q=>del (v,q)))⟫_ℂ‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg _)
    _ ≤ ‖scale κ‖ * ∑ v, (Fintype.card κ:ℝ)*‖X v‖ :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun v hv=>sign_form_bound _ _ _)) (norm_nonneg _)
    _ = Real.sqrt (Fintype.card κ:ℝ)*∑ v,‖X v‖ := by rw [← Finset.mul_sum,← mul_assoc,scale_card]
    _ ≤ Real.sqrt (Fintype.card κ:ℝ)*(4*‖∑ v,site v (X v)‖) :=
      mul_le_mul_of_nonneg_left hsum (Real.sqrt_nonneg _)
    _ ≤ Real.sqrt (Fintype.card κ:ℝ)*(4*(‖η‖*‖F‖*‖ξ‖)) := by gcongr
    _ = _ := by unfold F; ring

#print axioms localSlice_trace
#print axioms slice_block_sum
#print axioms operator_bound

end Block

end
end QuditLemma31.Slice
