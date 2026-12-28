import FarmerJohnson.FiniteBidual
import FarmerJohnson.IntegralCotypeDirectSum

/-! Actual ℓ₂ coordinate projection, its dual embedding, and the finite
dual sum bound obtained from Cauchy–Schwarz. -/
open scoped BigOperators ENNReal NNReal
namespace FarmerJohnson.Bidual
open NormedSpace
noncomputable section

variable {J : Type*} (E : J → Type*) [∀ j, NormedAddCommGroup (E j)]
  [∀ j, NormedSpace ℝ (E j)]

abbrev L2Sum := lp E 2

def coordLinear (j : J) : L2Sum E →ₗ[ℝ] E j where
  toFun x := x j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def coord (j : J) : L2Sum E →L[ℝ] E j :=
  (coordLinear E j).mkContinuous 1 (fun x => by
    change ‖x j‖ ≤ 1*‖x‖
    rw [one_mul]
    exact lp.norm_apply_le_norm (by norm_num : (2:ENNReal) ≠ 0) x j)

theorem coord_apply (j : J) (x : L2Sum E) : coord E j x = x j := rfl

theorem coord_norm_le (j : J) : ‖coord E j‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro x
  rw [coord_apply,one_mul]
  exact lp.norm_apply_le_norm (by norm_num : (2:ENNReal) ≠ 0) x j

def dualCoordLinear (j : J) : Dual ℝ (E j) →ₗ[ℝ] Dual ℝ (L2Sum E) where
  toFun f := f.comp (coord E j)
  map_add' f g := by ext x; rfl
  map_smul' c f := by ext x; rfl

def dualCoord (j : J) : Dual ℝ (E j) →L[ℝ] Dual ℝ (L2Sum E) :=
  (dualCoordLinear E j).mkContinuous 1 (fun f => by
    change ‖f.comp (coord E j)‖ ≤ 1*‖f‖
    rw [one_mul]
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro x
    change ‖f (coord E j x)‖ ≤ ‖f‖*‖x‖
    rw [coord_apply]
    exact (f.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      (lp.norm_apply_le_norm (by norm_num : (2:ENNReal) ≠ 0) x j) (norm_nonneg _)))

theorem dualCoord_apply (j : J) (f : Dual ℝ (E j)) (x : L2Sum E) :
    dualCoord E j f x = f (x j) := rfl

omit [∀ j, NormedSpace ℝ (E j)] in
theorem lpTwo_partial_squares (s : Finset J) (x : L2Sum E) :
    ∑ j ∈ s, ‖x j‖^2 ≤ ‖x‖^2 := by
  have h : HasSum (fun j => ‖x j‖^2) (‖x‖^2) := by
    simpa only [ENNReal.toReal_ofNat,Real.rpow_two] using
      lp.hasSum_norm (show 0 < (2:ENNReal).toReal by norm_num) x
  rw [← h.tsum_eq]
  exact h.summable.sum_le_tsum s (fun j _ => sq_nonneg _)

def finiteDual (s : Finset J) (f : ∀ j, Dual ℝ (E j)) : Dual ℝ (L2Sum E) :=
  ∑ j ∈ s, dualCoord E j (f j)

theorem finiteDual_apply (s : Finset J) (f : ∀ j, Dual ℝ (E j)) (x : L2Sum E) :
    finiteDual E s f x = ∑ j ∈ s, f j (x j) := by
  simp [finiteDual,ContinuousLinearMap.sum_apply,dualCoord_apply]

theorem finiteDual_norm_le (s : Finset J) (f : ∀ j, Dual ℝ (E j)) :
    ‖finiteDual E s f‖ ≤ Real.sqrt (∑ j ∈ s, ‖f j‖^2) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
  intro x
  rw [finiteDual_apply,Real.norm_eq_abs]
  calc
    _ ≤ ∑ j ∈ s, |f j (x j)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ s, ‖f j‖*‖x j‖ := Finset.sum_le_sum fun j _ => by
      simpa only [Real.norm_eq_abs] using (f j).le_opNorm (x j)
    _ ≤ _ := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun j => ‖f j‖) (fun j => ‖x j‖)
      have h' := mul_le_mul_of_nonneg_left (lpTwo_partial_squares E s x)
        (Finset.sum_nonneg (s:=s) (fun j _ => sq_nonneg ‖f j‖))
      have hsq : (Real.sqrt (∑ j ∈ s, ‖f j‖^2))^2 = ∑ j ∈ s, ‖f j‖^2 :=
        Real.sq_sqrt (Finset.sum_nonneg fun j _ => sq_nonneg _)
      have hM : 0 ≤ Real.sqrt (∑ j ∈ s, ‖f j‖^2) * ‖x‖ := by positivity
      apply (sq_le_sq₀ (Finset.sum_nonneg fun _ _ => by positivity) hM).mp
      rw [mul_pow,hsq]
      exact h.trans h'

end
end FarmerJohnson.Bidual
#print axioms FarmerJohnson.Bidual.coord_apply
#print axioms FarmerJohnson.Bidual.coord_norm_le
#print axioms FarmerJohnson.Bidual.dualCoord_apply
#print axioms FarmerJohnson.Bidual.lpTwo_partial_squares
#print axioms FarmerJohnson.Bidual.finiteDual_apply
#print axioms FarmerJohnson.Bidual.finiteDual_norm_le
