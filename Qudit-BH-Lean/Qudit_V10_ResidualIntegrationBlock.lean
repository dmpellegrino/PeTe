/- Section 3: concrete one-block evaluation of an elementary-tensor sum.
   The arbitrary local factors are expanded into matrix units, so Lemma 3.1
   applies without requiring a particular local matrix basis. -/
import Qudit_V10_Lemma31
import Qudit_V10_ExponentAveraging

open scoped BigOperators InnerProductSpace
open Finset
namespace QuditResidualIntegration
noncomputable section
open Classical QuditAmplification QuditLemma61 QuditMatrixLeft QuditLemma31.HS
open QuditTensorTwo QuditGlobalMatrixNorm
local notation "H(" I ")" => Sum2 I ℂ
local notation "Op(" I ")" => (H(I) →L[ℂ] H(I))
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000

section Block
variable {B κ W J : Type*} [Fintype B] [Fintype κ] [Nonempty κ]
  [Fintype W] [Nonempty W] [Fintype J]

/-- Sites chosen by every elementary tensor in the block, and its
    coefficient operator on the complement. -/
def coefficients (v : J → B) (X : J → Op(κ)) (Y : J → Op(W))
    (a : J → ℂ) (w : B) (p q : κ) : Op(W) :=
  ∑ i, if v i = w then (a i * X i (e q) p) • Y i else 0

theorem coefficients_trace (v : J → B) (X : J → Op(κ)) (Y : J → Op(W))
    (a : J → ℂ) (hX : ∀ i, QuditLocalHS.normalizedTrace (X i) = 0) :
    ∀ w : B, ∑ p, coefficients v X Y a w p p = 0 := by
  intro w
  unfold coefficients
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro i hi
  by_cases h : v i = w
  · simp only [if_pos h, ← Finset.sum_smul, ← Finset.mul_sum]
    have ht : ∑ p : κ, X i (e p) p = 0 := by
      have hh := hX i
      unfold QuditLocalHS.normalizedTrace at hh
      simp only [QuditLocalHS.col_eq_e] at hh
      apply (mul_eq_zero.mp hh).resolve_left
      exact div_ne_zero one_ne_zero (by exact_mod_cast Fintype.card_ne_zero)
    rw [ht,mul_zero,zero_smul]
  · simp [h]

theorem site_entry_erase (w : B) (T : Op(κ)) (x y : B → κ) :
    site w T (e y) x = T (e (y w)) (x w) *
      ∏ z ∈ Finset.univ.erase w, (1 : Op(κ)) (e (y z)) (x z) := by
  rw [site_coord, ← Finset.mul_prod_erase _ _ (mem_univ w)]
  simp only [if_pos rfl]
  congr 1
  apply Finset.prod_congr rfl
  intro z hz
  simp [(mem_erase.mp hz).1]

/-- Basis expansion in matrix units is proved pointwise; the only trace
    condition needed is the original zero trace of each local factor. -/
theorem expansion_block (w : B) (T : Op(κ)) (Y : Op(W)) (a : ℂ) :
    block w (fun p q => (a * T (e q) p) • Y) = a • tensor₂ (site w T) Y := by
  apply clm_ext_e
  intro y
  ext x
  rcases x with ⟨x,u⟩
  rcases y with ⟨y,z⟩
  unfold block
  simp only [ContinuousLinearMap.sum_apply, lp.coeFn_sum, Finset.sum_apply,
    tensor₂_coord, ContinuousLinearMap.smul_apply,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul]
  simp_rw [site_entry_erase, unit_coord]
  rw [Finset.sum_eq_single (x w)]
  · rw [Finset.sum_eq_single (y w)]
    · simp <;> ring
    · intro q hq hne
      simp [hne]
    · simp
  · intro p hp hne
    apply Finset.sum_eq_zero
    intro q hq
    simp [hne]
  · simp

theorem block_frequency (w : B) (Z : J → κ → κ → Op(W)) :
    block w (fun p q => ∑ i, Z i p q) = ∑ i, block w (Z i) := by
  apply clm_ext_e
  intro y
  ext x
  rcases x with ⟨x,u⟩
  rcases y with ⟨y,z⟩
  simp only [block, ContinuousLinearMap.sum_apply,lp.coeFn_sum, Finset.sum_apply,
    tensor₂_coord, Finset.mul_sum]
  let f (p q : κ) (i : J) := site w (unit p q) (e y) x * Z i p q (e z) u
  change (∑ p : κ, ∑ q : κ, ∑ i : J, f p q i) = ∑ i : J, ∑ p : κ, ∑ q : κ, f p q i
  calc
    _ = ∑ p : κ, ∑ i : J, ∑ q : κ, f p q i := by
      apply Finset.sum_congr rfl
      intro p _
      rw [Finset.sum_comm]
    _ = _ := Finset.sum_comm

theorem block_zero (w : B) : block w (fun _ _ : κ => (0 : Op(W))) = 0 := by
  apply clm_ext_e
  intro y
  ext x
  rcases x with ⟨x,u⟩
  rcases y with ⟨y,z⟩
  simp [block,ContinuousLinearMap.sum_apply, lp.coeFn_sum,tensor₂_coord]

theorem expansion (v : J → B) (X : J → Op(κ)) (Y : J → Op(W))
    (a : J → ℂ) :
    (∑ w, block w (coefficients v X Y a w)) =
      ∑ i, a i • tensor₂ (site (v i) (X i)) (Y i) := by
  unfold coefficients
  simp_rw [block_frequency]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_eq_single (v i)]
  · simp only [if_pos rfl]
    exact expansion_block _ _ _ _
  · intro w hw hne
    simp only [if_neg hne.symm]
    exact block_zero _
  · simp

/-- Random scalar evaluation of the one active site. -/
def localEval (w : B) (T : Op(κ)) (eps del : (B × κ) → Bool) : ℂ :=
  ∑ p : κ, ∑ q : κ, (scale κ * ((QuditLemma23.sgn (eps (w,p)) *
      QuditLemma23.sgn (del (w,q)) : ℝ) : ℂ)) * T (e q) p

theorem evaluation (v : J → B) (X : J → Op(κ)) (Y : J → Op(W))
    (a : J → ℂ) (eps del : (B × κ) → Bool) :
    QuditLemma31.Lower.reduced (coefficients v X Y a) eps del =
      ∑ i, (a i * localEval (v i) (X i) eps del) • Y i := by
  unfold QuditLemma31.Lower.reduced coefficients localEval
  simp only [Finset.smul_sum]
  -- Exchange all three finite indices with the elementary-tensor index.
  have he (w : B) (p q : κ) (i : J) :
      (scale κ * ((QuditLemma23.sgn (eps (w,p)) *
        QuditLemma23.sgn (del (w,q)) : ℝ) : ℂ)) •
        (if v i = w then (a i * X i (e q) p) • Y i else 0) =
      if v i = w then
        (a i * ((scale κ * ((QuditLemma23.sgn (eps (w,p)) *
          QuditLemma23.sgn (del (w,q)) : ℝ) : ℂ)) * X i (e q) p)) • Y i else 0 := by
    by_cases h : v i = w
    · simp only [if_pos h,smul_smul]
      congr 1
      ring
    · simp [h]
  simp_rw [he]
  let f (w : B) (p q : κ) (i : J) : Op(W) :=
    if v i = w then
        (a i * ((scale κ * ((QuditLemma23.sgn (eps (w,p)) *
          QuditLemma23.sgn (del (w,q)) : ℝ) : ℂ)) * X i (e q) p)) • Y i else 0
  change (∑ w : B, ∑ p : κ, ∑ q : κ, ∑ i : J, f w p q i) = _
  calc
    _ = ∑ w : B, ∑ p : κ, ∑ i : J, ∑ q : κ, f w p q i := by
      apply Finset.sum_congr rfl
      intro w _
      apply Finset.sum_congr rfl
      intro p _
      rw [Finset.sum_comm]
    _ = ∑ w : B, ∑ i : J, ∑ p : κ, ∑ q : κ, f w p q i := by
      apply Finset.sum_congr rfl
      intro w _
      rw [Finset.sum_comm]
    _ = ∑ i : J, ∑ w : B, ∑ p : κ, ∑ q : κ, f w p q i := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.sum_eq_single (v i)]
      · simp only [f, if_pos rfl, Finset.mul_sum, Finset.sum_smul]
      · intro w hw hn
        simp [f,hn.symm]
      · simp

/-- Simultaneous concrete operator-norm and expected Hilbert–Schmidt
    bounds for one active site in each elementary tensor. -/
theorem one_block (v : J → B) (X : J → Op(κ)) (Y : J → Op(W))
    (a : J → ℂ) (hX : ∀ i, QuditLocalHS.normalizedTrace (X i) = 0) :
    (∀ eps del : (B×κ) → Bool,
      ‖∑ i, (a i * localEval (v i) (X i) eps del) • Y i‖ ≤
        4*Real.sqrt (Fintype.card κ : ℝ) * ‖∑ i, a i • tensor₂ (site (v i) (X i)) (Y i)‖) ∧
    ‖matrixHS (∑ i, a i • tensor₂ (site (v i) (X i)) (Y i))‖ / 3 ≤
      (𝔼 eps : (B×κ) → Bool, 𝔼 del : (B×κ) → Bool,
        ‖matrixHS (∑ i, (a i * localEval (v i) (X i) eps del) • Y i)‖) := by
  have h := QuditLemma31.lemma31 (coefficients v X Y a)
    (coefficients_trace v X Y a hX)
  simpa only [expansion,evaluation] using h

end Block

#print axioms coefficients_trace
#print axioms expansion
#print axioms evaluation
#print axioms one_block
end
end QuditResidualIntegration
