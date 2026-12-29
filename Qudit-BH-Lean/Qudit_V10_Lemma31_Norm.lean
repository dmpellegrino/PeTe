/- Spectral proof of the one-site operator norm bound. -/
import Qudit_V10_LocalHS
import Qudit_V10_PiIso
import Qudit_V10_Lemma61_PiConj
import Qudit_V10_GlobalMatrixNorm
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.LinearAlgebra.Trace
open scoped BigOperators InnerProductSpace InnerProduct
namespace QuditLemma31.Norm
noncomputable section
open Classical QuditLemma61 QuditAmplification QuditLocalHS QuditPiConj
local notation "H(" I ")" => Sum2 I ℂ
local notation "Op(" I ")" => (H(I) →L[ℂ] H(I))
set_option maxHeartbeats 1000000
variable {κ ν : Type*} [Fintype κ] [Nonempty κ] [Fintype ν]

def standardBasis : OrthonormalBasis κ ℂ H(κ) :=
  (HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ H(κ))).toOrthonormalBasis

theorem standardBasis_apply (i : κ) : standardBasis i = e i := by
  unfold standardBasis
  rw [HilbertBasis.coe_toOrthonormalBasis]
  rfl

theorem trace_basis {α : Type*} [Fintype α] (B : OrthonormalBasis α ℂ H(κ)) (X : Op(κ)) :
    (LinearMap.trace ℂ H(κ)) X.toLinearMap = ∑ i, ⟪B i,X (B i)⟫_ℂ := by
  rw [LinearMap.trace_eq_matrix_trace ℂ B.toBasis]
  unfold Matrix.trace
  simp [LinearMap.toMatrix_apply,OrthonormalBasis.coe_toBasis_repr_apply,OrthonormalBasis.repr_apply_apply]

theorem sum_basis_eq_trace {α : Type*} [Fintype α] (B : OrthonormalBasis α ℂ H(κ)) (X : Op(κ)) :
    (1/(Fintype.card κ : ℂ)) * ∑ i, ⟪B i,X (B i)⟫_ℂ = normalizedTrace X := by
  rw [← trace_basis,trace_basis standardBasis]
  simp [normalizedTrace,standardBasis_apply,inner_e,col_eq_e]

theorem diag_exists (X : Op(κ)) (hX : X†=X) :
    ∃ (W : H(κ) ≃ₗᵢ[ℂ] H(Fin (Fintype.card κ))) (lam : Fin (Fintype.card κ)→ℝ),
      (∀ i, W (X (W.symm (e i))) = (lam i : ℂ) • e i) ∧
      ((∑ i, lam i : ℝ) : ℂ) = (Fintype.card κ : ℂ) * normalizedTrace X := by
  letI : FiniteDimensional ℂ H(κ) := FiniteDimensional.of_surjective
    (finiteLpEquiv κ).symm.toLinearMap (finiteLpEquiv κ).symm.surjective
  have hs : X.toLinearMap.IsSymmetric := by
    intro x y
    change ⟪X x,y⟫_ℂ = ⟪x,X y⟫_ℂ
    rw [← ContinuousLinearMap.adjoint_inner_right,hX]
  let B := hs.eigenvectorBasis (finrank_lp κ)
  let lam := hs.eigenvalues (finrank_lp κ)
  let W := B.toHilbertBasis.repr
  have he (i : Fin (Fintype.card κ)) : W.symm (e i) = B i := by
    change B.toHilbertBasis i = B i
    rw [OrthonormalBasis.coe_toHilbertBasis]
  refine ⟨W,lam,?_,?_⟩
  · intro i
    rw [he]
    have h := hs.apply_eigenvectorBasis (finrank_lp κ) i
    change X (B i) = (lam i : ℂ) • B i at h
    rw [h,map_smul,←he,W.apply_symm_apply]
  · have hB := sum_basis_eq_trace B X
    have h (i : Fin (Fintype.card κ)) : ⟪B i,X (B i)⟫_ℂ = (lam i : ℂ) := by
      have he' := hs.apply_eigenvectorBasis (finrank_lp κ) i
      change X (B i) = (lam i : ℂ) • B i at he'
      rw [he',inner_smul_right,inner_self_eq_norm_sq_to_K,B.orthonormal.norm_eq_one]
      norm_num
    simp_rw [h] at hB
    push_cast
    have hcard : (Fintype.card κ : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    field_simp [hcard] at hB
    simpa [mul_comm] using hB

theorem diag_norm_le {I : Type*} [Fintype I] (T : Op(I)) (lam : I→ℝ)
    (hT : ∀ i, T (e i) = (lam i : ℂ) • e i) (M : ℝ) (hM : 0≤M)
    (hlam : ∀ i, |lam i| ≤ M) : ‖T‖ ≤ M := by
  apply ContinuousLinearMap.opNorm_le_bound _ hM
  intro x
  have hc (i : I) : T x i = (lam i : ℂ)*x i := by
    calc
      T x i = T (∑ j, x j • e j) i := congrArg (fun f => T f i) (finite_basis_sum x)
      _ = _ := by
        simp only [map_sum,map_smul,hT,lp.coeFn_sum,Finset.sum_apply,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul]
        change (∑ j, x j * ((lam j : ℂ) * e j i)) = _
        rw [Finset.sum_eq_single i]
        · simp [e,lp.single_apply,mul_comm]
        · intro j hj hji
          simp [e,lp.single_apply,hji,ne_comm]
        · simp
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hM (norm_nonneg _))).mp
  rw [norm_sq_tsum,tsum_fintype,mul_pow,norm_sq_tsum,tsum_fintype,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  rw [hc,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs]
  gcongr
  exact hlam i

theorem hermitian_sums (X : ν→Op(κ)) (A : ν→Op(ν→κ))
    (hX : ∀ v, (X v)† = X v) (htr : ∀ v, normalizedTrace (X v)=0)
    (hA : ∀ v x y, A v (e y) x = ∏ w, (if w=v then X v else 1) (e (y w)) (x w)) :
    ∑ v, ‖X v‖ ≤ 2 * ‖∑ v,A v‖ := by
  choose W lam hW hlam using fun v => diag_exists (X v) (hX v)
  let K := Fin (Fintype.card κ)
  letI : Nonempty K := Fin.pos_iff_nonempty.mp Fintype.card_pos
  obtain ⟨U,hU⟩ := QuditPiIso.piIso_exists κ K ν W
  have hzero (v : ν) : ∑ i, lam v i = 0 := by
    have h := hlam v
    rw [htr,mul_zero] at h
    exact_mod_cast h
  let m (v : ν) := Finset.univ.inf' Finset.univ_nonempty (lam v)
  let M (v : ν) := Finset.univ.sup' Finset.univ_nonempty (lam v)
  have hm (v : ν) (i : K) : m v ≤ lam v i := Finset.inf'_le _ (Finset.mem_univ i)
  have hM (v : ν) (i : K) : lam v i ≤ M v := Finset.le_sup' _ (Finset.mem_univ i)
  have hm0 (v : ν) : m v ≤ 0 := by
    by_contra! h
    have hp : 0 < ∑ i, lam v i := Finset.sum_pos (fun i hi => lt_of_lt_of_le h (hm v i)) Finset.univ_nonempty
    linarith [hzero v]
  have hM0 (v : ν) : 0 ≤ M v := by
    by_contra! h
    have hp : ∑ i, lam v i < 0 := Finset.sum_neg (fun i hi => lt_of_le_of_lt (hM v i) h) Finset.univ_nonempty
    linarith [hzero v]
  choose im him him' using fun v => Finset.exists_mem_eq_inf' (Finset.univ_nonempty : (Finset.univ : Finset K).Nonempty) (lam v)
  choose iM hiM hiM' using fun v => Finset.exists_mem_eq_sup' (Finset.univ_nonempty : (Finset.univ : Finset K).Nonempty) (lam v)
  have hb (v : ν) : ‖X v‖ ≤ M v - m v := by
    rw [← QuditGlobalMatrixNorm.unitaryConj_norm (W v) (X v)]
    apply diag_norm_le _ (lam v) (hW v) _ (sub_nonneg.mpr ((hm0 v).trans (hM0 v)))
    intro i
    exact abs_le.mpr ⟨by linarith [hm v i,hM0 v],by linarith [hM v i,hm0 v]⟩
  have huDiag (v : ν) (x : ν→K) :
      QuditGlobalMatrixNorm.unitaryConj U (A v) (e x) x = (lam v (x v) : ℂ) := by
    have hh := piIso_conj_factorized U W (A v) (fun w => if w=v then X v else 1)
      (by intro x y; simpa only [inner_e] using hU y x)
      (by intro x y; simp only [inner_e]; exact hA v x y) x x
    simp only [inner_e] at hh
    change QuditGlobalMatrixNorm.unitaryConj U (A v) (e x) x = _ at hh
    rw [hh,Finset.prod_eq_single v]
    · simp only [if_pos rfl]
      change W v (X v ((W v).symm (e (x v)))) (x v) = _
      rw [hW]
      simp [e,lp.single_apply]
    · intro i hi hiv
      simp only [if_neg hiv,unitaryConj,toCLM,ContinuousLinearMap.comp_apply]
      change W i ((W i).symm (e (x i))) (x i) = 1
      rw [LinearIsometryEquiv.apply_symm_apply]
      simp [e,lp.single_apply]
    · simp
  have hsum (x : ν→K) : |∑ v, lam v (x v)| ≤ ‖∑ v,A v‖ := by
    let B := QuditGlobalMatrixNorm.unitaryConj U (∑ v,A v)
    have hc : B (e x) x = ((∑ v, lam v (x v) : ℝ) : ℂ) := by
      unfold B
      rw [QuditGlobalMatrixNorm.unitaryConj_sum]
      simp only [ContinuousLinearMap.sum_apply,lp.coeFn_sum,Finset.sum_apply,huDiag,Complex.ofReal_sum]
    have h1 := lp.norm_apply_le_norm (by norm_num : (2:ENNReal) ≠ 0) (B (e x)) x
    rw [hc,Complex.norm_real,Real.norm_eq_abs] at h1
    have h2 := B.le_opNorm (e x)
    rw [norm_e,mul_one] at h2
    exact (h1.trans h2).trans_eq (QuditGlobalMatrixNorm.unitaryConj_norm U _)
  calc
    _ ≤ ∑ v, (M v - m v) := Finset.sum_le_sum (fun v hv => hb v)
    _ = (∑ v,M v) - (∑ v,m v) := Finset.sum_sub_distrib
    _ ≤ _ := by
      have h1 := (abs_le.mp (hsum iM)).2
      have h2 := (abs_le.mp (hsum im)).1
      simp_rw [← hiM'] at h1
      simp_rw [← him'] at h2
      linarith


def rePart {I : Type*} (T : Op(I)) : Op(I) := (1/2 : ℂ) • (T + T†)
def imPart {I : Type*} (T : Op(I)) : Op(I) := (-Complex.I/2 : ℂ) • (T - T†)

theorem rePart_sa {I : Type*} (T : Op(I)) : (rePart T)† = rePart T := by
  simp only [rePart,map_smulₛₗ,map_add,ContinuousLinearMap.adjoint_adjoint]
  have h : (starRingEnd ℂ) (1/2 : ℂ) = 1/2 := by
    rw [map_div₀,map_one,Complex.conj_ofNat]
  rw [h,add_comm]

theorem imPart_sa {I : Type*} (T : Op(I)) : (imPart T)† = imPart T := by
  simp only [imPart,map_smulₛₗ,map_sub,ContinuousLinearMap.adjoint_adjoint]
  rw [← neg_sub T (T†),smul_neg,← neg_smul]
  congr 1
  simp [Complex.conj_I,Complex.conj_ofNat]
  ring

theorem rePart_norm {I : Type*} (T : Op(I)) : ‖rePart T‖ ≤ ‖T‖ := by
  have hs := (T+T†).opNorm_smul_le (1/2 : ℂ)
  change ‖rePart T‖ ≤ _ at hs
  have h : ‖(1/2 : ℂ)‖ = 1/2 := by norm_num [norm_div]
  rw [h] at hs
  have h' := norm_add_le T (T†)
  rw [ContinuousLinearMap.adjoint.norm_map] at h'
  linarith

theorem imPart_norm {I : Type*} (T : Op(I)) : ‖imPart T‖ ≤ ‖T‖ := by
  have hs := (T-T†).opNorm_smul_le (-Complex.I/2 : ℂ)
  change ‖imPart T‖ ≤ _ at hs
  have h : ‖(-Complex.I/2 : ℂ)‖ = 1/2 := by norm_num [norm_div]
  rw [h] at hs
  have h' := norm_sub_le T (T†)
  rw [ContinuousLinearMap.adjoint.norm_map] at h'
  linarith

theorem re_im {I : Type*} (T : Op(I)) : T = rePart T + Complex.I • imPart T := by
  unfold rePart imPart
  have hc : Complex.I * (-Complex.I/2) = (1/2 : ℂ) := by
    calc
      _ = -(Complex.I*Complex.I)/2 := by ring
      _ = _ := by rw [Complex.I_mul_I]; norm_num
  rw [smul_smul,hc,smul_add,smul_sub]
  module

theorem adj_entry {I : Type*} (T : Op(I)) (x y : I) :
    (T†) (e y) x = star (T (e x) y) := by
  rw [← inner_e x,ContinuousLinearMap.adjoint_inner_right,← inner_e y (T (e x))]
  exact (inner_conj_symm (𝕜 := ℂ) (T (e x)) (e y)).symm

theorem trace_adj (T : Op(κ)) : normalizedTrace (T†) = star (normalizedTrace T) := by
  simp only [normalizedTrace,col_eq_e,adj_entry,star_mul,star_sum,star_div,star_one]
  simp [mul_comm]

theorem trace_re (T : Op(κ)) (hT : normalizedTrace T = 0) :
    normalizedTrace (rePart T) = 0 := by
  have hT' := trace_adj T
  simp [hT] at hT'
  unfold normalizedTrace at hT hT' ⊢
  simp only [rePart,ContinuousLinearMap.smul_apply,ContinuousLinearMap.add_apply,lp.coeFn_smul,
    lp.coeFn_add,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_add_distrib,← Finset.mul_sum]
  ring_nf at hT hT' ⊢
  linear_combination hT/2 + hT'/2

theorem trace_im (T : Op(κ)) (hT : normalizedTrace T = 0) :
    normalizedTrace (imPart T) = 0 := by
  have hT' := trace_adj T
  simp [hT] at hT'
  unfold normalizedTrace at hT hT' ⊢
  simp only [imPart,ContinuousLinearMap.smul_apply,ContinuousLinearMap.sub_apply,lp.coeFn_smul,
    lp.coeFn_sub,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_sub_distrib,← Finset.mul_sum]
  ring_nf at hT hT' ⊢
  linear_combination -Complex.I*hT/2 + Complex.I*hT'/2

theorem siteParts (v : ν) (T : Op(κ)) (A : Op(ν→κ))
    (hA : ∀ x y,A (e y) x = ∏ w, (if w=v then T else 1) (e (y w)) (x w)) :
    (∀ x y,rePart A (e y) x = ∏ w,(if w=v then rePart T else 1) (e (y w)) (x w)) ∧
    (∀ x y,imPart A (e y) x = ∏ w,(if w=v then imPart T else 1) (e (y w)) (x w)) := by
  have h (x y : ν→κ) : A (e y) x = T (e (y v)) (x v) *
      ∏ w ∈ Finset.univ.erase v, e (y w) (x w) := by
    rw [hA,← Finset.prod_erase_mul _ _ (Finset.mem_univ v),mul_comm]
    congr 1
    · simp
    · apply Finset.prod_congr rfl
      intro w hw
      simp [(Finset.mem_erase.mp hw).1]
  have ha (x y : ν→κ) : (A†) (e y) x = (T†) (e (y v)) (x v) *
      ∏ w ∈ Finset.univ.erase v, e (y w) (x w) := by
    rw [adj_entry,h,star_mul,star_prod,adj_entry,mul_comm]
    congr 1
    apply Finset.prod_congr rfl
    intro w hw
    rw [← inner_e,← inner_e (x w),e_inner,e_inner]
    by_cases heq : y w = x w <;> simp [heq,eq_comm] <;> aesop
  constructor <;> intro x y
  · rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ v),mul_comm,if_pos rfl]
    simp only [rePart,ContinuousLinearMap.smul_apply,ContinuousLinearMap.add_apply,lp.coeFn_smul,
      lp.coeFn_add,Pi.smul_apply,Pi.add_apply,smul_eq_mul,h,ha,if_pos rfl]
    rw [← add_mul,← mul_assoc]
    congr 1
    apply Finset.prod_congr rfl
    intro w hw
    simp [(Finset.mem_erase.mp hw).1]
  · rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ v),mul_comm,if_pos rfl]
    simp only [imPart,ContinuousLinearMap.smul_apply,ContinuousLinearMap.sub_apply,lp.coeFn_smul,
      lp.coeFn_sub,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,h,ha,if_pos rfl]
    rw [← sub_mul,← mul_assoc]
    congr 1
    apply Finset.prod_congr rfl
    intro w hw
    simp [(Finset.mem_erase.mp hw).1]

theorem rePart_sum {I α : Type*} (s : Finset α) (T : α→Op(I)) :
    rePart (∑ i ∈ s,T i) = ∑ i ∈ s,rePart (T i) := by
  simp only [rePart,map_sum,← Finset.sum_add_distrib,Finset.smul_sum]

theorem imPart_sum {I α : Type*} (s : Finset α) (T : α→Op(I)) :
    imPart (∑ i ∈ s,T i) = ∑ i ∈ s,imPart (T i) := by
  simp only [imPart,map_sum,← Finset.sum_sub_distrib,Finset.smul_sum]

theorem general_sums (X : ν→Op(κ)) (A : ν→Op(ν→κ))
    (htr : ∀ v,normalizedTrace (X v)=0)
    (hA : ∀ v x y,A v (e y) x = ∏ w,(if w=v then X v else 1) (e (y w)) (x w)) :
    ∑ v,‖X v‖ ≤ 4*‖∑ v,A v‖ := by
  have hr := hermitian_sums (fun v=>rePart (X v)) (fun v=>rePart (A v))
    (fun v=> rePart_sa _) (fun v=>trace_re _ (htr v)) (fun v=>(siteParts _ _ _ (hA v)).1)
  have hi := hermitian_sums (fun v=>imPart (X v)) (fun v=>imPart (A v))
    (fun v=> imPart_sa _) (fun v=>trace_im _ (htr v)) (fun v=>(siteParts _ _ _ (hA v)).2)
  rw [← rePart_sum] at hr
  rw [← imPart_sum] at hi
  have hs : ∑ v,‖X v‖ ≤ ∑ v,‖rePart (X v)‖ + ∑ v,‖imPart (X v)‖ := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro v hv
    have h := norm_add_le (rePart (X v)) (Complex.I • imPart (X v))
    rw [← re_im] at h
    have hn := (imPart (X v)).opNorm_smul_le Complex.I
    rw [Complex.norm_I,one_mul] at hn
    linarith
  linarith [rePart_norm (∑ v,A v),imPart_norm (∑ v,A v)]


end
end QuditLemma31.Norm
#print axioms QuditLemma31.Norm.general_sums
#print axioms QuditLemma31.Norm.hermitian_sums
#print axioms QuditLemma31.Norm.diag_exists
