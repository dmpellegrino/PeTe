/- Concrete site partial-traces for block reduction. -/
import Qudit_V10_PartialTrace
import Qudit_V10_Lemma61_TensorPi
open scoped BigOperators InnerProductSpace
namespace QuditBlockConcrete
open Classical QuditAmplification QuditLemma61 QuditTensorTwo QuditGlobalMatrixNorm QuditPartialTrace QuditTensorPi
noncomputable section
local notation "H(" I ")" => Sum2 I ℂ
local notation "Op(" I ")" => H(I) →L[ℂ] H(I)
variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [Nonempty I]

theorem trace_factorized (X : V → Op(I)) (T : Op(V → I))
    (hT : ∀ x y, T (e y) x = ∏ v, X v (e (y v)) (x v)) :
    normalizedTrace T = ∏ v, normalizedTrace (X v) := by
  unfold normalizedTrace
  simp_rw [hT]
  rw [Fintype.card_fun,Finset.prod_mul_distrib]
  simp only [Finset.prod_const,Finset.card_univ,Nat.cast_pow,inv_pow]
  congr 1
  simpa using (Finset.prod_univ_sum (fun _ : V => (Finset.univ : Finset I))
    (fun v i => X v (e i) i)).symm

theorem factorized_one (X : V → Op(I)) (T : Op(V → I))
    (hT : ∀ x y, T (e y) x = ∏ v, X v (e (y v)) (x v))
    (hX : ∀ v, X v = 1) : T = 1 := by
  apply clm_ext_e
  intro y
  ext x
  rw [hT]
  simp_rw [hX]
  by_cases h : x = y
  · subst y
    simp [e,lp.single_apply]
  · have hw : ∃ v, x v ≠ y v := by
      by_contra! hf
      exact h (funext hf)
    obtain ⟨v,hv⟩ := hw
    rw [Finset.prod_eq_zero (Finset.mem_univ v)]
    · simp [e,lp.single_apply,h]
    · simp [e,lp.single_apply,hv]


def split (S : Finset V) : (V → I) ≃ ((↥S → I) × ({v : V // v ∉ S} → I)) :=
  Equiv.piEquivPiSubtypeProd (fun v => v ∈ S) (fun _ => I)

def siteTraceFun (S : Finset V) (T : Op(V → I)) : Op(V → I) :=
  unitaryConj (liftEquiv (split (I:=I) S)).symm
    (reinserted (unitaryConj (liftEquiv (split (I:=I) S)) T))

theorem siteTrace_norm (S : Finset V) (T : Op(V → I)) : ‖siteTraceFun S T‖ ≤ ‖T‖ := by
  unfold siteTraceFun
  rw [unitaryConj_norm, ← unitaryConj_norm (liftEquiv (split (I:=I) S)) T]
  exact reinserted_norm _

theorem compression_add {A B : Type*} (T U : Op(A × B)) (i : A) :
    compression (T+U) i = compression T i + compression U i := by
  ext x j
  simp [compression, map_add, lp.coeFn_add]

theorem compression_smul {A B : Type*} (z : ℂ) (T : Op(A × B)) (i : A) :
    compression (z • T) i = z • compression T i := by
  ext x j
  simp [compression, map_smul, lp.coeFn_smul]

theorem reinserted_add {A B : Type*} [Fintype A] [Nonempty A] (T U : Op(A × B)) :
    reinserted (T+U) = reinserted T + reinserted U := by
  simp only [reinserted,ptrace,compression_add,Finset.sum_add_distrib,smul_add,flatAmp_add]

theorem reinserted_smul {A B : Type*} [Fintype A] [Nonempty A] (z : ℂ) (T : Op(A × B)) :
    reinserted (z • T) = z • reinserted T := by
  simp only [reinserted,ptrace,compression_smul, ← Finset.smul_sum, smul_smul,flatAmp_smul]
  rw [mul_comm]

def siteTrace (S : Finset V) : Op(V → I) →L[ℝ] Op(V → I) :=
  let f : Op(V → I) →ₗ[ℝ] Op(V → I) :=
    { toFun := siteTraceFun S
      map_add' := by intro T U; simp [siteTraceFun,unitaryConj_add,reinserted_add]
      map_smul' := by
        intro a T
        change siteTraceFun S ((a : ℂ) • T) = (a : ℂ) • siteTraceFun S T
        unfold siteTraceFun
        rw [unitaryConj_smul _ (a:ℂ),reinserted_smul (a:ℂ),unitaryConj_smul] }
  f.mkContinuous 1 (by intro T; simpa using siteTrace_norm S T)

theorem siteTrace_opNorm (S : Finset V) : ‖siteTrace (I:=I) S‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  exact (siteTrace_norm S x).trans_eq (one_mul _).symm

theorem split_factorized (S : Finset V) (Ts : V → Op(I)) (T : Op(V → I))
    (hT : ∀ x y, T (e y) x = ∏ v, Ts v (e (y v)) (x v)) :
    ∃ (X : Op(↥S → I)) (Y : Op({v : V // v ∉ S} → I)),
      (∀ x y, X (e y) x = ∏ v : ↥S, Ts v (e (y v)) (x v)) ∧
      (∀ x y, Y (e y) x = ∏ v : {v : V // v ∉ S}, Ts v (e (y v)) (x v)) ∧
      unitaryConj (liftEquiv (split (I:=I) S)) T = tensor₂ X Y := by
  obtain ⟨X,hX⟩ := tensorPi_exists I ↥S (fun v => Ts v)
  obtain ⟨Y,hY⟩ := tensorPi_exists I {v : V // v ∉ S} (fun v => Ts v)
  simp only [inner_e] at hX hY
  refine ⟨X,Y,hX,hY,?_⟩
  apply clm_ext_e
  intro y
  ext x
  rw [tensor₂_coord,hX,hY,unitaryConj_apply]
  have he : (liftEquiv (split (I:=I) S)).symm (e y) = e ((split (I:=I) S).symm y) := by
    apply (liftEquiv (split (I:=I) S)).injective
    simp [liftEquiv_e]
  rw [he,liftEquiv_coord,hT]
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun v => v ∈ S)]
  congr 1
  · apply Finset.prod_congr
    · ext v; simp
    · intro v _
      simp only [split, Equiv.piEquivPiSubtypeProd_symm_apply, dif_pos v.property]
  · apply Finset.prod_congr
    · ext v; simp
    · intro v _
      simp only [split, Equiv.piEquivPiSubtypeProd_symm_apply, dif_neg v.property]

theorem siteTrace_support (S U : Finset V) (Ts : V → Op(I)) (T : Op(V → I))
    (hT : ∀ x y, T (e y) x = ∏ v, Ts v (e (y v)) (x v))
    (hzero : ∀ v ∈ U, normalizedTrace (Ts v) = 0)
    (hone : ∀ v ∉ U, Ts v = 1) :
    siteTrace S T = if ∃ v ∈ U, v ∈ S then 0 else T := by
  change siteTraceFun S T = _
  obtain ⟨X,Y,hX,hY,hconj⟩ := split_factorized S Ts T hT
  unfold siteTraceFun
  rw [hconj]
  by_cases h : ∃ v ∈ U, v ∈ S
  · obtain ⟨v,hv,hvs⟩ := h
    have hz : normalizedTrace X = 0 := by
      have hh := trace_factorized (fun v : ↥S => Ts v) X hX
      refine hh.trans ?_
      apply Finset.prod_eq_zero (Finset.mem_univ (⟨v,hvs⟩ : ↥S))
      exact hzero v hv
    have hh : ∃ v ∈ U, v ∈ S := ⟨v,hv,hvs⟩
    rw [if_pos hh,reinserted_tensor_zero X Y hz,unitaryConj_zero]
  · rw [if_neg h]
    have hx : X = 1 := factorized_one _ _ hX (fun v => hone v (fun hv => h ⟨v,hv,v.property⟩))
    rw [hx,reinserted_tensor_one,← hx,← hconj]
    ext x j
    simp only [unitaryConj_apply,LinearIsometryEquiv.symm_symm,
      LinearIsometryEquiv.apply_symm_apply,LinearIsometryEquiv.symm_apply_apply]

/-- Complete block reduction on finite elementary tensor expansions,
with normalized partial traces constructed above rather than assumed. -/
theorem block_reduction_full {J : Type*} [Fintype J] {r : ℕ} (hr : 0 < r)
    (S : J → Finset V) (hS : ∀ i, (S i).card = r)
    (Ts : J → V → Op(I)) (A : J → Op(V → I)) (a : J → ℂ)
    (hA : ∀ i x y, A i (e y) x = ∏ v, Ts i v (e (y v)) (x v))
    (hzero : ∀ i v, v ∈ S i → normalizedTrace (Ts i v) = 0)
    (hone : ∀ i v, v ∉ S i → Ts i v = 1)
    (N : Seminorm ℝ (Op(V → I))) (M : ℝ) (hM : 0 ≤ M)
    (hlocal : ∀ c : V → Fin r,
      N (QuditBlockReduction.select S (fun i => a i • A i) c) ≤
        M * ‖QuditBlockReduction.select S (fun i => a i • A i) c‖) :
    N (∑ i,a i • A i) ≤ (2 * Real.exp 1)^r * M * ‖∑ i,a i • A i‖ := by
  apply QuditBlockReduction.reduction hr S (fun i => a i • A i) hS N M hM hlocal
    (fun c l => siteTrace (Finset.univ.filter (fun v => c v = l)))
    (fun _ _ => siteTrace_opNorm _)
  intro c l i
  let E := Finset.univ.filter (fun v => c v = l)
  change siteTraceFun E (a i • A i) = _
  have hsc : siteTraceFun E (a i • A i) = a i • siteTraceFun E (A i) := by
    simp [siteTraceFun,unitaryConj_smul,reinserted_smul]
  rw [hsc]
  have hs := siteTrace_support E (S i) (Ts i) (A i) (hA i) (hzero i) (hone i)
  change siteTraceFun E (A i) = _ at hs
  rw [hs]
  have he : (∃ v ∈ S i, v ∈ E) ↔ (∃ v ∈ S i, c v = l) := by simp [E]
  by_cases h : ∃ v ∈ S i, c v = l
  · simp [h,he.mpr h]
  · simp [h, show ¬∃ v ∈ S i,v ∈ E from fun h' => h (he.mp h')]

#print axioms block_reduction_full
#print axioms trace_factorized
#print axioms siteTrace_opNorm
#print axioms siteTrace_support
end
end QuditBlockConcrete
