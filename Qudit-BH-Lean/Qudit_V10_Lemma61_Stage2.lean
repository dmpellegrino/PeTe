/- Stage 2 of Qudit BH Lemma 6.1: concrete sign conjugation on products of word spaces,
   and the global signed block estimate. -/
import Qudit_V10_Lemma61

open scoped BigOperators InnerProductSpace InnerProduct

namespace QuditLemma61.Stage2
noncomputable section
open Classical QuditLemma61
local notation "ℓ²(" I ")" => lp (fun _ : I => ℂ) 2

section Phase

variable {ι : Type*}
def IsSign (z : ℂ) : Prop := z = 1 ∨ z = -1

theorem sign_mul {x y : ℂ} (hx : IsSign x) (hy : IsSign y) : IsSign (x*y) := by
  rcases hx with hx|hx <;> rcases hy with hy|hy <;> simp [IsSign,hx,hy]

theorem sign_sq {x : ℂ} (hx : IsSign x) : x*x = 1 := by
  rcases hx with hx|hx <;> simp [hx]

theorem sign_neg_one_pow (n : ℕ) : IsSign ((-1 : ℂ)^n) := by
  induction n with
  | zero => exact Or.inl (pow_zero _)
  | succ n ih => rw [pow_succ]; exact sign_mul ih (Or.inr rfl)

theorem phaseFamily (f : ι → ℂ) (hf : ∀ i, IsSign (f i)) :
    Orthonormal ℂ (fun i => f i • e i) := by
  classical
  rw [orthonormal_iff_ite]
  intro i j
  rw [inner_smul_left,inner_smul_right,e_inner]
  by_cases h : i = j
  · subst j
    rcases hf i with hi|hi <;> simp [hi]
  · simp [h]

def phaseIso (f : ι → ℂ) (hf : ∀ i, IsSign (f i)) :
    ℓ²(ι) →ₗᵢ[ℂ] ℓ²(ι) :=
  (phaseFamily f hf).orthogonalFamily.linearIsometry

def phaseOp (f : ι → ℂ) (hf : ∀ i, IsSign (f i)) :
    ℓ²(ι) →L[ℂ] ℓ²(ι) := (phaseIso f hf).toContinuousLinearMap

@[simp] theorem phaseOp_e (f : ι → ℂ) (hf : ∀ i, IsSign (f i)) (i : ι) :
    phaseOp f hf (e i) = f i • e i := by
  classical
  unfold phaseOp phaseIso
  rw [LinearIsometry.coe_toContinuousLinearMap,e,OrthogonalFamily.linearIsometry_apply_single]
  simp [LinearIsometry.toSpanSingleton_apply]
  rfl

theorem phaseOp_iso (f : ι → ℂ) (hf : ∀ i, IsSign (f i)) :
    (phaseOp f hf)† ∘L phaseOp f hf = 1 :=
  (ContinuousLinearMap.norm_map_iff_adjoint_comp_self _).mp (phaseIso f hf).norm_map

theorem phaseOp_invol (f : ι → ℂ) (hf : ∀ i, IsSign (f i)) :
    phaseOp f hf ∘L phaseOp f hf = 1 := by
  apply clm_ext_e
  intro i
  rw [ContinuousLinearMap.comp_apply,phaseOp_e,map_smul,phaseOp_e,smul_smul,sign_sq (hf i),one_smul]
  rfl

theorem phaseOp_self_adjoint (f : ι → ℂ) (hf : ∀ i, IsSign (f i)) :
    (phaseOp f hf)† = phaseOp f hf := by
  let T := phaseOp f hf
  have h := phaseOp_iso f hf
  have h' := phaseOp_invol f hf
  change T† = T
  calc
    T† = T† ∘L (T ∘L T) := by rw [h']; rfl
    _ = (T† ∘L T) ∘L T := (ContinuousLinearMap.comp_assoc _ _ _).symm
    _ = T := by rw [h]; rfl

def conjugate (f : ι → ℂ) (hf : ∀ i, IsSign (f i)) (T : ℓ²(ι) →L[ℂ] ℓ²(ι)) :
    ℓ²(ι) →L[ℂ] ℓ²(ι) := phaseOp f hf ∘L (T ∘L phaseOp f hf)

theorem conjugate_norm_le (f : ι → ℂ) (hf : ∀ i, IsSign (f i)) (T : ℓ²(ι) →L[ℂ] ℓ²(ι)) :
    ‖conjugate f hf T‖ ≤ ‖T‖ := by
  have hh := compress_norm_le T (phaseOp f hf) (phaseOp_iso f hf)
  simpa only [compress,conjugate,phaseOp_self_adjoint] using hh

theorem conjugate_invol (f : ι → ℂ) (hf : ∀ i, IsSign (f i)) (T : ℓ²(ι) →L[ℂ] ℓ²(ι)) :
    conjugate f hf (conjugate f hf T) = T := by
  apply ContinuousLinearMap.ext
  intro x
  change phaseOp f hf (phaseOp f hf (T (phaseOp f hf (phaseOp f hf x)))) = T x
  have h (y : ℓ²(ι)) : phaseOp f hf (phaseOp f hf y) = y :=
    DFunLike.congr_fun (phaseOp_invol f hf) y
  rw [h,h]

theorem conjugate_norm_eq (f : ι → ℂ) (hf : ∀ i, IsSign (f i)) (T : ℓ²(ι) →L[ℂ] ℓ²(ι)) :
    ‖conjugate f hf T‖ = ‖T‖ := by
  apply le_antisymm (conjugate_norm_le f hf T)
  have h := conjugate_norm_le f hf (conjugate f hf T)
  rwa [conjugate_invol] at h

theorem conjugate_sum {J : Type*} (f : ι → ℂ) (hf : ∀ i, IsSign (f i)) (t : Finset J)
    (T : J → ℓ²(ι) →L[ℂ] ℓ²(ι)) :
    conjugate f hf (∑ j ∈ t, T j) = ∑ j ∈ t, conjugate f hf (T j) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [conjugate]
  | insert j t h ih =>
    rw [Finset.sum_insert h,Finset.sum_insert h,← ih]
    simp [conjugate, ContinuousLinearMap.add_comp,ContinuousLinearMap.comp_add]

theorem conjugate_smul (f : ι → ℂ) (hf : ∀ i, IsSign (f i)) (c : ℂ)
    (T : ℓ²(ι) →L[ℂ] ℓ²(ι)) :
    conjugate f hf (c • T) = c • conjugate f hf T := by
  simp [conjugate,ContinuousLinearMap.smul_comp,ContinuousLinearMap.comp_smul]

end Phase

section TensorWords

variable {A ν : Type*}

def localSwap (a : Option A) : Word A ≃ Word A :=
  match a with
  | none => Equiv.refl _
  | some a => wordSwap A a

@[simp] theorem localSwap_invol (a : Option A) (w : Word A) :
    localSwap a (localSwap a w) = w := by
  cases a <;> simp [localSwap,wordSwap_invol]

def tensorSwap (S : ν → Option A) : (ν → Word A) ≃ (ν → Word A) where
  toFun w v := localSwap (S v) (w v)
  invFun w v := localSwap (S v) (w v)
  left_inv w := funext (fun v => localSwap_invol (S v) (w v))
  right_inv w := funext (fun v => localSwap_invol (S v) (w v))

def tensorOperator (S : ν → Option A) : ℓ²(ν → Word A) →L[ℂ] ℓ²(ν → Word A) :=
  (liftEquiv (tensorSwap S)).toContinuousLinearEquiv.toContinuousLinearMap

@[simp] theorem tensorOperator_e (S : ν → Option A) (w : ν → Word A) :
    tensorOperator S (e w) = e (tensorSwap S w) := liftEquiv_e _ _

def siteMultiplier (a : Option A) : ℂ := if a = none then 1 else -1

theorem local_parity (a : Option A) (w : Word A) :
    (-1 : ℂ) ^ (localSwap a w).val.length =
      siteMultiplier a * (-1 : ℂ) ^ w.val.length := by
  cases a with
  | none => simp [localSwap,siteMultiplier]
  | some a =>
    obtain ⟨w,hw⟩ := w
    change (-1 : ℂ) ^ (push A a w).length = siteMultiplier (some a) * (-1) ^ w.length
    cases w with
    | nil => simp [push,siteMultiplier]
    | cons b w =>
      by_cases hab : a = b
      · subst b
        simp [push,siteMultiplier,pow_succ]
      · simp [push,siteMultiplier,hab,pow_succ]

def phaseFactor (J : Finset ν) (w : ν → Word A) : ℂ :=
  ∏ v ∈ J, (-1 : ℂ) ^ (w v).val.length

theorem phaseFactor_sign (J : Finset ν) (w : ν → Word A) : IsSign (phaseFactor J w) := by
  classical
  induction J using Finset.induction_on with
  | empty => exact Or.inl (Finset.prod_empty)
  | insert j J hj ih =>
    unfold phaseFactor at *
    rw [Finset.prod_insert hj]
    exact sign_mul (sign_neg_one_pow _) ih

def blockMultiplier (J : Finset ν) (S : ν → Option A) : ℂ :=
  ∏ v ∈ J, siteMultiplier (S v)

theorem phaseFactor_tensorSwap (J : Finset ν) (S : ν → Option A) (w : ν → Word A) :
    phaseFactor J (tensorSwap S w) = blockMultiplier J S * phaseFactor J w := by
  unfold phaseFactor blockMultiplier
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro v hv
  exact local_parity (S v) (w v)

theorem tensor_sign_conjugation (J : Finset ν) (S : ν → Option A) :
    conjugate (phaseFactor J) (phaseFactor_sign J) (tensorOperator S) =
      blockMultiplier J S • tensorOperator S := by
  apply clm_ext_e
  intro w
  unfold conjugate
  simp only [ContinuousLinearMap.comp_apply,phaseOp_e,map_smul,tensorOperator_e,
    ContinuousLinearMap.smul_apply,smul_smul,phaseFactor_tensorSwap]
  have hh := sign_sq (phaseFactor_sign J w)
  rw [show phaseFactor J w * (blockMultiplier J S * phaseFactor J w) =
      blockMultiplier J S by
    rw [mul_left_comm,hh,mul_one]]

end TensorWords

section BlockSigns

variable {A ν I : Type*}

def signValue (ε : ν → Bool) (v : ν) : ℂ := if ε v then -1 else 1

def polynomial (t : Finset I) (a : I → ℂ) (S : I → ν → Option A) :
    ℓ²(ν → Word A) →L[ℂ] ℓ²(ν → Word A) :=
  ∑ i ∈ t, a i • tensorOperator (S i)

def projection (t : Finset I) (a : I → ℂ) (S : I → ν → Option A) (v : ν) :
    ℓ²(ν → Word A) →L[ℂ] ℓ²(ν → Word A) :=
  ∑ i ∈ t, if S i v ≠ none then a i • tensorOperator (S i) else 0

theorem projection_parity (t : Finset I) (a : I → ℂ) (S : I → ν → Option A) (v : ν) :
    projection t a S v =
      (1/2 : ℂ) • (polynomial t a S -
        conjugate (phaseFactor {v}) (phaseFactor_sign {v}) (polynomial t a S)) := by
  unfold projection polynomial
  rw [conjugate_sum,← Finset.sum_sub_distrib,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [conjugate_smul,tensor_sign_conjugation]
  simp only [blockMultiplier,Finset.prod_singleton,siteMultiplier]
  by_cases h : S i v = none
  · simp [h]
  · rw [if_pos h, if_neg h]
    rw [neg_one_smul]
    module

def OneInBlock (E : Finset ν) (S : ν → Option A) : Prop :=
  ∃ x ∈ E, S x ≠ none ∧ ∀ v ∈ E, v ≠ x → S v = none

theorem blockMultiplier_eq_sign (E : Finset ν) (ε : ν → Bool)
    (S : ν → Option A) (x : ν) (hx : x ∈ E) (hSx : S x ≠ none)
    (hS : ∀ v ∈ E, v ≠ x → S v = none) :
    blockMultiplier (E.filter fun v => ε v) S = signValue ε x := by
  classical
  unfold blockMultiplier signValue
  cases hex : ε x with
  | false =>
    simp only [hex,Bool.false_eq_true,if_false]
    apply Finset.prod_eq_one
    intro v hv
    have hm := Finset.mem_filter.mp hv
    have hne : v ≠ x := by
      intro h
      subst v
      simp [hex] at hm
    simp [siteMultiplier,hS v hm.1 hne]
  | true =>
    simp only [hex,if_true]
    rw [Finset.prod_eq_single x]
    · simp [siteMultiplier,hSx]
    · intro v hv hne
      exact if_pos (hS v (Finset.mem_filter.mp hv).1 hne)
    · intro hn
      exact False.elim (hn (Finset.mem_filter.mpr ⟨hx, by simp [hex]⟩))

theorem site_sum_eq_sign {H : Type*} [AddCommMonoid H] [Module ℂ H]
    (E : Finset ν) (ε : ν → Bool) (S : ν → Option A)
    (x : ν) (hx : x ∈ E) (hSx : S x ≠ none)
    (hS : ∀ v ∈ E, v ≠ x → S v = none) (b : H) :
    (∑ v ∈ E, signValue ε v • (if S v ≠ none then b else 0)) =
      signValue ε x • b := by
  classical
  rw [Finset.sum_eq_single x]
  · simp [hSx]
  · intro v hv hne
    simp [hS v hv hne]
  · intro hn
    exact False.elim (hn hx)

theorem block_sign_identity (t : Finset I) (a : I → ℂ) (S : I → ν → Option A)
    (E : Finset ν) (ε : ν → Bool) (hblock : ∀ i ∈ t, OneInBlock E (S i)) :
    (∑ v ∈ E, signValue ε v • projection t a S v) =
      conjugate (phaseFactor (E.filter fun v => ε v))
        (phaseFactor_sign (E.filter fun v => ε v)) (polynomial t a S) := by
  unfold projection polynomial
  simp only [Finset.smul_sum]
  rw [Finset.sum_comm,conjugate_sum]
  apply Finset.sum_congr rfl
  intro i hi
  obtain ⟨x,hx,hSx,hS⟩ := hblock i hi
  rw [site_sum_eq_sign E ε (S i) x hx hSx hS,
      conjugate_smul,tensor_sign_conjugation,
      blockMultiplier_eq_sign E ε (S i) x hx hSx hS]
  simp [smul_smul,mul_comm]

theorem block_signed_norm (t : Finset I) (a : I → ℂ) (S : I → ν → Option A)
    (E : Finset ν) (ε : ν → Bool) (hblock : ∀ i ∈ t, OneInBlock E (S i)) :
    ‖∑ v ∈ E, signValue ε v • projection t a S v‖ = ‖polynomial t a S‖ := by
  rw [block_sign_identity t a S E ε hblock,conjugate_norm_eq]

theorem blocks_signed_norm {L : Type*} (t : Finset I) (a : I → ℂ) (S : I → ν → Option A)
    (B : Finset L) (E : L → Finset ν) (ε : ν → Bool)
    (hblocks : ∀ b ∈ B, ∀ i ∈ t, OneInBlock (E b) (S i)) :
    ‖∑ b ∈ B, ∑ v ∈ E b, signValue ε v • projection t a S v‖ ≤
      B.card * ‖polynomial t a S‖ := by
  calc
    _ ≤ ∑ b ∈ B, ‖∑ v ∈ E b, signValue ε v • projection t a S v‖ :=
      norm_sum_le _ _
    _ = _ := by
      calc
        _ = ∑ b ∈ B, ‖polynomial t a S‖ := by
          apply Finset.sum_congr rfl
          intro b hb
          exact block_signed_norm t a S (E b) ε (hblocks b hb)
        _ = _ := by simp

theorem global_signed_norm [Fintype ν] {L : Type*} (t : Finset I) (a : I → ℂ)
    (S : I → ν → Option A) (B : Finset L) (E : L → Finset ν) (ε : ν → Bool)
    (hblocks : ∀ b ∈ B, ∀ i ∈ t, OneInBlock (E b) (S i))
    (hdisj : (↑B : Set L).PairwiseDisjoint E)
    (hcover : B.biUnion E = Finset.univ) :
    ‖∑ v, signValue ε v • projection t a S v‖ ≤ B.card * ‖polynomial t a S‖ := by
  rw [← hcover,Finset.sum_biUnion hdisj]
  exact blocks_signed_norm t a S B E ε hblocks

end BlockSigns

#print axioms conjugate_norm_eq
#print axioms tensor_sign_conjugation
#print axioms projection_parity
#print axioms block_sign_identity
#print axioms block_signed_norm
#print axioms global_signed_norm

end
end QuditLemma61.Stage2
