import FarmerJohnson.DRDeterminant
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.MeanInequalities

/-! Finite covariance matrices; existence of a maximal determinant
probability weighting and quantitative estimates on its inverse. -/
noncomputable section
open Matrix Set
open scoped BigOperators Matrix
namespace FarmerJohnson.DR
variable {n k : ℕ}

def covariance (a : Fin k → Fin n → ℝ) (w : Fin k → ℝ) :
    Matrix (Fin n) (Fin n) ℝ := ∑ s, w s • outer (a s)

theorem covariance_apply (a : Fin k → Fin n → ℝ) (w : Fin k → ℝ) (i j : Fin n) :
    covariance a w i j = ∑ s, w s * (a s i * a s j) := by
  simp [covariance,outer,vecMulVec_apply,Matrix.sum_apply]

theorem covariance_bilinear (a : Fin k → Fin n → ℝ) (w : Fin k → ℝ) (x y : Fin n → ℝ) :
    x ⬝ᵥ (covariance a w *ᵥ y) = ∑ s, w s * (a s ⬝ᵥ x) * (a s ⬝ᵥ y) := by
  simp only [dotProduct,mulVec,covariance_apply,Finset.mul_sum,Finset.sum_mul]
  calc
    _ = ∑ i : Fin n, ∑ s : Fin k, ∑ j : Fin n,
          x i * (w s * (a s i * a s j) * y j) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.sum_comm]
    _ = ∑ s : Fin k, ∑ i : Fin n, ∑ j : Fin n,
          x i * (w s * (a s i * a s j) * y j) := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro s hs
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      ring

theorem covariance_posSemidef (a : Fin k → Fin n → ℝ) (w : Fin k → ℝ)
    (hw : ∀ i, 0 ≤ w i) : (covariance a w).PosSemidef := by
  constructor
  · ext i j
    simp only [conjTranspose_apply, covariance_apply]
    change (∑ s, w s * (a s j * a s i)) = ∑ s, w s * (a s i * a s j)
    apply Finset.sum_congr rfl
    intro s hs
    ring
  · intro x
    have hstar : star x = x := by ext i; rfl
    rw [hstar,covariance_bilinear]
    apply Finset.sum_nonneg
    intro i hi
    nlinarith [mul_nonneg (hw i) (sq_nonneg (a i ⬝ᵥ x))]

theorem covariance_posDef (a : Fin k → Fin n → ℝ) (w : Fin k → ℝ)
    (hw : ∀ i, 0 < w i)
    (hspan : ∀ x : Fin n → ℝ, x ≠ 0 → ∃ i, a i ⬝ᵥ x ≠ 0) :
    (covariance a w).PosDef := by
  refine ⟨(covariance_posSemidef a w (fun i => (hw i).le)).1,?_⟩
  intro x hx
  have hstar : star x = x := by ext i; rfl
  rw [hstar,covariance_bilinear]
  obtain ⟨i,hi⟩ := hspan x hx
  apply Finset.sum_pos'
  · intro j hj
    nlinarith [mul_nonneg (hw j).le (sq_nonneg (a j ⬝ᵥ x))]
  · refine ⟨i,Finset.mem_univ _,?_⟩
    have H := mul_pos (hw i) (sq_pos_of_ne_zero hi)
    nlinarith

theorem covariance_linear (a : Fin k → Fin n → ℝ) (w v : Fin k → ℝ) (s t : ℝ) :
    covariance a (s • w + t • v) = s • covariance a w + t • covariance a v := by
  ext i j
  simp only [covariance_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Pi.add_apply,
    Pi.smul_apply,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro l hl
  ring

theorem covariance_single (a : Fin k → Fin n → ℝ) (i : Fin k) :
    covariance a (Pi.single i 1) = outer (a i) := by
  classical
  unfold covariance
  rw [Finset.sum_eq_single i]
  · simp
  · intro j hj hji
    simp [Pi.single_eq_of_ne hji]
  · simp

theorem continuous_det_covariance (a : Fin k → Fin n → ℝ) :
    Continuous (fun w : Fin k → ℝ => (covariance a w).det) := by
  simp only [Matrix.det_apply,covariance_apply]
  fun_prop

theorem exists_max_covariance (hn : 0 < n) (hk : 0 < k) (a : Fin k → Fin n → ℝ)
    (hspan : ∀ x : Fin n → ℝ, x ≠ 0 → ∃ i, a i ⬝ᵥ x ≠ 0) :
    ∃ w : Fin k → ℝ, w ∈ stdSimplex ℝ (Fin k) ∧ (covariance a w).PosDef ∧
      ∀ i, quad (covariance a w)⁻¹ (a i) ≤ 2*(n:ℝ) := by
  classical
  let w₀ : Fin k → ℝ := fun _ => (k:ℝ)⁻¹
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  have hw₀ : w₀ ∈ stdSimplex ℝ (Fin k) := by
    constructor
    · intro i; exact inv_nonneg.mpr hk'.le
    · simp [w₀,hk'.ne']
  obtain ⟨w,hw,hmax⟩ := (isCompact_stdSimplex (ι := Fin k)).exists_isMaxOn
    ⟨w₀,hw₀⟩ (continuous_det_covariance a).continuousOn
  let A := covariance a w
  have hAd : 0 < A.det := ((covariance_posDef a w₀ (fun _ => inv_pos.mpr hk') hspan).det_pos).trans_le
    (hmax hw₀)
  have hAps := covariance_posSemidef a w hw.1
  have hAp : A.PosDef := by
    refine ⟨hAps.1,?_⟩
    intro x hx
    apply lt_of_le_of_ne (hAps.2 x)
    intro h
    have hz := (hAps.dotProduct_mulVec_zero_iff x).mp h.symm
    have H : A⁻¹ *ᵥ (A *ᵥ x) = x := by
      rw [mulVec_mulVec,nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hAd.ne'),one_mulVec]
    rw [hz,mulVec_zero] at H
    exact hx H.symm
  refine ⟨w,hw,hAp,fun i => quad_inv_le_of_det_max hn A hAd _ ?_ ?_⟩
  · simpa [quad] using hAp.inv.posSemidef.2 (a i)
  · intro t ht ht1
    let v : Fin k → ℝ := Pi.single i 1
    have hv : v ∈ stdSimplex ℝ (Fin k) := single_mem_stdSimplex ℝ i
    have hw' : (1-t) • w + t • v ∈ stdSimplex ℝ (Fin k) := by
      constructor
      · intro j
        change 0 ≤ (1-t)*w j+t*v j
        exact add_nonneg (mul_nonneg (by linarith) (hw.1 j)) (mul_nonneg ht (hv.1 j))
      · change (∑ j, ((1-t)*w j+t*v j)) = 1
        rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,hw.2,hv.2]
        ring
    have H := hmax hw'
    change (covariance a ((1-t) • w + t • v)).det ≤ (covariance a w).det at H
    simpa only [covariance_linear,v,covariance_single,A] using H

#print axioms FarmerJohnson.DR.covariance_apply
#print axioms FarmerJohnson.DR.covariance_bilinear
#print axioms FarmerJohnson.DR.covariance_posSemidef
#print axioms FarmerJohnson.DR.covariance_posDef
#print axioms FarmerJohnson.DR.covariance_linear
#print axioms FarmerJohnson.DR.covariance_single
#print axioms FarmerJohnson.DR.continuous_det_covariance
#print axioms FarmerJohnson.DR.exists_max_covariance
end FarmerJohnson.DR
