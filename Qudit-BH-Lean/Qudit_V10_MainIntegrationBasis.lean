/- Orthonormal local bases (varying with the site) and the exact support
   coefficient decomposition used in the final BH estimate. -/
import Qudit_V10_Lemma31_HS
import Qudit_V10_ExponentGrouped
import Qudit_V10_PartialTrace

open scoped BigOperators InnerProductSpace InnerProduct
namespace QuditMainIntegration
open Classical QuditAmplification QuditLemma61 QuditMatrixLeft QuditLocalHS
  QuditExponentSelection QuditLemma31.HS
noncomputable section
set_option maxHeartbeats 1500000
set_option linter.unusedSectionVars false
local instance (priority := 10000) decEqUniform (α : Type*) : DecidableEq α := Classical.decEq α

abbrev Op (I : Type*) := Sum2 I ℂ →L[ℂ] Sum2 I ℂ

variable {ν κ A : Type*} [Fintype ν] [Fintype κ] [Fintype A]

/-- The local basis conditions are allowed to vary freely with the site.
    No self-adjointness of basis elements is required for this bridge. -/
def BasisValid (X : ν → Option A → Op κ) : Prop :=
  (∀ v, X v none = 1) ∧
  (∀ v i j, QuditLocalHS.normalizedTrace ((X v i)† ∘L X v j) =
    if i=j then 1 else 0)

def tensorWord (X : ν → Option A → Op κ) (w : ν → Option A) : Op (ν → κ) :=
  Classical.choose (QuditTensorPi.tensorPi_exists κ ν (fun v => X v (w v)))

theorem tensorWord_coord (X : ν → Option A → Op κ) (w : ν → Option A) (x y : ν → κ) :
    tensorWord X w (e y) x = ∏ v, X v (w v) (e (y v)) (x v) := by
  simpa only [tensorWord,inner_e] using
    (Classical.choose_spec (QuditTensorPi.tensorPi_exists κ ν (fun v => X v (w v))) x y)

theorem local_traceless [Nonempty κ] (X : ν → Option A → Op κ) (hX : BasisValid X)
    (v : ν) (a : A) : QuditLocalHS.normalizedTrace (X v (some a)) = 0 := by
  have h := hX.2 v none (some a)
  rw [← matrixHS_inner, ← hsInner, hX.1,hsInner_one_left] at h
  simpa using h

/-- The two normalized trace realizations are identical. -/
theorem trace_eq (T : Op κ) :
    QuditPartialTrace.normalizedTrace T = QuditLocalHS.normalizedTrace T := by
  simp only [QuditPartialTrace.normalizedTrace,QuditLocalHS.normalizedTrace,col_eq_e,one_div]

theorem local_traceless' [Nonempty κ] (X : ν → Option A → Op κ) (hX : BasisValid X)
    (v : ν) (a : A) : QuditPartialTrace.normalizedTrace (X v (some a)) = 0 := by
  rw [trace_eq]
  exact local_traceless X hX v a

theorem word_inner [Nonempty κ] (X : ν → Option A → Op κ) (hX : BasisValid X)
    (w z : ν → Option A) : hsInner (tensorWord X w) (tensorWord X z) =
      if w=z then 1 else 0 := by
  rw [hsInner_factorized _ _ _ _ (tensorWord_coord X w) (tensorWord_coord X z)]
  simp only [hsInner,matrixHS_inner,hX.2]
  by_cases h : w=z
  · subst z
    simp
  · have h' : ∃ v, w v ≠ z v := by
      by_contra hh
      push_neg at hh
      exact h (funext hh)
    obtain ⟨v,hv⟩ := h'
    rw [if_neg h]
    apply Finset.prod_eq_zero (Finset.mem_univ v)
    simp [hv]

theorem word_orthonormal [Nonempty κ] (X : ν → Option A → Op κ) (hX : BasisValid X) :
    Orthonormal ℂ (fun w : ν → Option A => matrixHS (tensorWord X w)) := by
  rw [orthonormal_iff_ite]
  exact word_inner X hX

def wordSupport (w : ν → Option A) : Finset ν :=
  Finset.univ.filter (fun v => (w v).isSome)

@[simp] theorem mem_wordSupport (w : ν → Option A) (v : ν) :
    v ∈ wordSupport w ↔ (w v).isSome := by simp [wordSupport]

variable {d : ℕ}

def siteOrder (S : Supports ν d) : ↥S.val ≃ Fin d :=
  Finset.equivFinOfCardEq S.property

def groupWord (S : Supports ν d) (t : Fin d → A) : ν → Option A :=
  fun v => if h : v ∈ S.val then some (t (siteOrder S ⟨v,h⟩)) else none

@[simp] theorem support_groupWord (S : Supports ν d) (t : Fin d → A) :
    wordSupport (groupWord S t) = S.val := by
  ext v
  by_cases h : v ∈ S.val <;> simp [groupWord,h]

theorem groupWord_injective (S : Supports ν d) :
    Function.Injective (groupWord (A:=A) S) := by
  intro t u h
  funext j
  let v := (siteOrder S).symm j
  have hv := congrFun h v.val
  simpa only [groupWord,dif_pos v.property,Subtype.coe_eta,
    Equiv.apply_symm_apply,Option.some.injEq,v] using hv

theorem groupWord_pair_injective :
    Function.Injective (fun p : Supports ν d × (Fin d → A) => groupWord p.1 p.2) := by
  rintro ⟨S,t⟩ ⟨T,u⟩ h
  change groupWord S t = groupWord T u at h
  have hS : S=T := Subtype.ext (by simpa using congrArg wordSupport h)
  subst T
  rw [groupWord_injective S h]

abbrev DegreeWords (ν A : Type*) [Fintype ν] (d : ℕ) :=
  {w : ν → Option A // (wordSupport w).card = d}

/-- Grouping by support is an exact reindexing (not a padding assumption). -/
def groupedEquiv : (Supports ν d × (Fin d → A)) ≃ DegreeWords ν A d :=
  Equiv.ofBijective
    (fun p => ⟨groupWord p.1 p.2, by simp [p.1.property]⟩)
    (by
      constructor
      · intro p q h
        exact groupWord_pair_injective (congrArg Subtype.val h)
      · intro w
        let S : Supports ν d := ⟨wordSupport w.val,w.property⟩
        let t : Fin d → A := fun j =>
          let v := (siteOrder S).symm j
          (w.val v.val).get (by
            have hv := v.property
            change v.val ∈ wordSupport w.val at hv
            simpa only [mem_wordSupport] using hv)
        refine ⟨(S,t),Subtype.ext ?_⟩
        funext v
        change groupWord S t v = w.val v
        by_cases h : v ∈ S.val
        · rw [groupWord,dif_pos h]
          change some (t (siteOrder S ⟨v,h⟩)) = w.val v
          simp only [t,Equiv.symm_apply_apply]
          exact Option.some_get _
        · rw [groupWord,dif_neg h]
          have hh : ¬ (w.val v).isSome := by
            simpa only [S,mem_wordSupport] using h
          cases hv : w.val v <;> simp_all)

theorem matrixHS_smul {I : Type*} [Fintype I] (z : ℂ) (T : Op I) :
    matrixHS (z • T) = z • matrixHS T := by
  ext ⟨i,j⟩
  simp [matrixHS_apply,lp.coeFn_smul,mul_left_comm]

theorem matrixHS_injective {I : Type*} [Fintype I] [Nonempty I] :
    Function.Injective (matrixHS (κ:=I)) := by
  intro T U h
  apply clm_ext_e
  intro i
  ext j
  have hh := congrArg (fun v : Sum2 (I × I) ℂ => v (i,j)) h
  simp only [matrixHS_apply,col_eq_e] at hh
  have hs : scale I ≠ 0 := by
    unfold scale
    exact_mod_cast inv_ne_zero (Real.sqrt_ne_zero'.2 (by exact_mod_cast Fintype.card_pos))
  exact mul_left_cancel₀ hs hh

def coeff (X : ν → Option A → Op κ) (T : Op (ν → κ)) (w : ν → Option A) : ℂ :=
  hsInner (tensorWord X w) T

theorem coeff_trace [Nonempty κ] (X : ν → Option A → Op κ)
    (T : Op (ν → κ)) (w : ν → Option A) :
    coeff X T w = QuditLocalHS.normalizedTrace ((tensorWord X w)† ∘L T) := by
  exact matrixHS_inner _ _

/-- Concrete expansion in the tensor word basis, with all normalized
   trace coefficients, including the zero-support component. -/
theorem word_expansion [Nonempty κ] (X : ν → Option A → Op κ) (hX : BasisValid X)
    (hc : Fintype.card (Option A) = Fintype.card κ * Fintype.card κ) (T : Op (ν → κ)) :
    (∑ w : ν → Option A, coeff X T w • tensorWord X w) = T := by
  let E := Sum2 ((ν → κ) × (ν → κ)) ℂ
  letI : FiniteDimensional ℂ E := FiniteDimensional.of_surjective
    (finiteLpEquiv ((ν→κ)×(ν→κ))).symm.toLinearMap
      (finiteLpEquiv ((ν→κ)×(ν→κ))).symm.surjective
  have hv := word_orthonormal X hX
  have hcard : Fintype.card (ν → Option A) = Module.finrank ℂ E := by
    simp only [E,finrank_lp,Fintype.card_fun,Fintype.card_prod,hc]
    rw [mul_pow]
  have hsp := hv.linearIndependent.span_eq_top_of_card_eq_finrank hcard
  let OB := OrthonormalBasis.mk hv (by rw [hsp])
  have hOB : ∀ w, OB w = matrixHS (tensorWord X w) := by
    intro w
    exact congrFun (OrthonormalBasis.coe_mk hv _) w
  apply matrixHS_injective
  rw [matrixHS_sum]
  simp_rw [matrixHS_smul]
  simpa only [hOB,coeff,hsInner] using OB.sum_repr' (matrixHS T)

def groupPart (X : ν → Option A → Op κ) (b : Supports ν d → (Fin d → A) → ℂ)
    (S : Supports ν d) : Op (ν → κ) :=
  ∑ t, b S t • tensorWord X (groupWord S t)

def groupOperator (X : ν → Option A → Op κ) (b : Supports ν d → (Fin d → A) → ℂ) :
    Op (ν → κ) := ∑ S, groupPart X b S

theorem groupPart_parseval_sq [Nonempty κ] (X : ν → Option A → Op κ) (hX : BasisValid X)
    (b : Supports ν d → (Fin d → A) → ℂ) (S : Supports ν d) :
    ‖matrixHS (groupPart X b S)‖^2 = ∑ t, ‖b S t‖^2 := by
  have ho := (word_orthonormal X hX).comp (groupWord (A:=A) S) (groupWord_injective S)
  have hh := ho.inner_sum (b S) (b S) Finset.univ
  change ⟪∑ t, b S t • matrixHS (tensorWord X (groupWord S t)),
      ∑ t, b S t • matrixHS (tensorWord X (groupWord S t))⟫_ℂ =
        ∑ t, (starRingEnd ℂ) (b S t) * b S t at hh
  have he : matrixHS (groupPart X b S) = ∑ t, b S t • matrixHS (tensorWord X (groupWord S t)) := by
    rw [groupPart,matrixHS_sum]
    simp_rw [matrixHS_smul]
  rw [← he,inner_self_eq_norm_sq_to_K] at hh
  simp_rw [Complex.conj_mul',← Complex.ofReal_pow] at hh
  apply Complex.ofReal_injective
  simpa only [Complex.ofReal_sum, Complex.ofReal_pow] using hh

theorem groupPart_parseval [Nonempty κ] (X : ν → Option A → Op κ) (hX : BasisValid X)
    (b : Supports ν d → (Fin d → A) → ℂ) (S : Supports ν d) :
    ‖matrixHS (groupPart X b S)‖ = Real.sqrt (∑ t, ‖b S t‖^2) := by
  rw [← groupPart_parseval_sq X hX b S,Real.sqrt_sq (norm_nonneg _)]

theorem groupOperator_coeff [Nonempty κ] (X : ν → Option A → Op κ) (hX : BasisValid X)
    (b : Supports ν d → (Fin d → A) → ℂ) (S : Supports ν d) (t : Fin d → A) :
    coeff X (groupOperator X b) (groupWord S t) = b S t := by
  let f : Supports ν d × (Fin d → A) → ν → Option A := fun p => groupWord p.1 p.2
  have ho := (word_orthonormal X hX).comp f groupWord_pair_injective
  have hh := ho.inner_right_fintype (fun p => b p.1 p.2) (S,t)
  change ⟪matrixHS (tensorWord X (groupWord S t)),
      ∑ p : Supports ν d × (Fin d → A), b p.1 p.2 • matrixHS (tensorWord X (groupWord p.1 p.2))⟫_ℂ = _ at hh
  rw [Fintype.sum_prod_type] at hh
  rw [coeff,hsInner,groupOperator,matrixHS_sum]
  simp_rw [groupPart,matrixHS_sum,matrixHS_smul]
  exact hh

/-- The exact support condition expressed via the actual orthonormal tensor
    trace coefficients. -/
def ExactDegree (X : ν → Option A → Op κ) (T : Op (ν → κ)) (d : ℕ) : Prop :=
  ∀ w : ν → Option A, (wordSupport w).card ≠ d → coeff X T w = 0

theorem exactDegree_groupOperator [Nonempty κ] (X : ν → Option A → Op κ)
    (hX : BasisValid X) (hc : Fintype.card (Option A) = Fintype.card κ * Fintype.card κ)
    (T : Op (ν → κ)) (hd : ExactDegree X T d) :
    groupOperator (d:=d) X (fun S t => coeff X T (groupWord S t)) = T := by
  calc
    _ = (∑ w : DegreeWords ν A d, coeff X T w.val • tensorWord X w.val) := by
      rw [groupOperator]
      simp_rw [groupPart]
      have hp := Fintype.sum_prod_type (fun p : Supports ν d × (Fin d → A) => coeff X T (groupWord p.1 p.2) • tensorWord X (groupWord p.1 p.2))
      rw [← hp]
      exact Fintype.sum_equiv (groupedEquiv (ν:=ν) (A:=A) (d:=d))
        (fun p : Supports ν d × (Fin d → A) => coeff X T (groupWord p.1 p.2) • tensorWord X (groupWord p.1 p.2))
        (fun w : DegreeWords ν A d => coeff X T w.val • tensorWord X w.val) (fun _ => rfl)
    _ = (∑ w : ν → Option A, coeff X T w • tensorWord X w) := by
      rw [← Fintype.sum_subtype_add_sum_subtype (fun w : ν → Option A => (wordSupport w).card = d)]
      have hz : (∑ w : {w : ν → Option A // (wordSupport w).card ≠ d},
          coeff X T w.val • tensorWord X w.val) = 0 := by
        apply Finset.sum_eq_zero
        intro w _
        rw [hd w.val w.property,zero_smul]
      rw [hz,add_zero]
    _ = T := word_expansion X hX hc T

end
end QuditMainIntegration
#print axioms QuditMainIntegration.word_orthonormal
#print axioms QuditMainIntegration.groupedEquiv
#print axioms QuditMainIntegration.word_expansion
#print axioms QuditMainIntegration.groupPart_parseval
#print axioms QuditMainIntegration.groupOperator_coeff
#print axioms QuditMainIntegration.exactDegree_groupOperator
