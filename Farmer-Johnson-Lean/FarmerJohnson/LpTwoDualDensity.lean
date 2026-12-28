import FarmerJohnson.LpTwoBidual
open scoped BigOperators ENNReal NNReal Topology
open Filter
namespace FarmerJohnson.Bidual
open NormedSpace
noncomputable section
variable {J : Type*} [DecidableEq J] (E : J → Type*) [∀ j, NormedAddCommGroup (E j)]
  [∀ j, NormedSpace ℝ (E j)] [∀ j, FiniteDimensional ℝ (E j)]

def dualFamily (f : Dual ℝ (L2Sum E)) (j : J) : Dual ℝ (E j) :=
  f.comp (lp.singleContinuousLinearMap ℝ E 2 j)

omit [∀ j, FiniteDimensional ℝ (E j)] in
theorem dualFamily_apply (f : Dual ℝ (L2Sum E)) (j : J) (x : E j) :
    dualFamily E f j x = f (lp.single 2 j x) := rfl

theorem dualFamily_partial_sq (f : Dual ℝ (L2Sum E)) (s : Finset J) :
    ∑ j ∈ s, ‖dualFamily E f j‖^2 ≤ ‖f‖^2 := by
  classical
  let g (j : J) := dualFamily E f j
  choose w hw he using fun j => exists_norming_le_one (fun j => Dual ℝ (E j)) j (g j)
  let y (j : J) : E j := (bidualEquiv (E j)).symm (w j)
  have hy : ∀ j, ‖y j‖ ≤ 1 := fun j => by simpa [y] using hw j
  have hy' (j : J) : g j (y j) = ‖g j‖ :=
    (bidualInverse_apply (E j) (w j) (g j)).trans (he j)
  let z (j : J) : E j := ‖g j‖ • y j
  let C : ℝ := ∑ j ∈ s, ‖g j‖^2
  let x : L2Sum E := ∑ j ∈ s, lp.single 2 j (z j)
  have hz : ∀ j, ‖z j‖ ≤ ‖g j‖ := fun j => by
    dsimp [z]
    exact (norm_smul_le _ _).trans (by
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact (mul_le_mul_of_nonneg_left (hy j) (norm_nonneg _)).trans_eq (mul_one _))
  have hx : ‖x‖^2 ≤ C := by
    change ‖∑ j ∈ s, lp.single 2 j (z j)‖^2 ≤ C
    have h := lp.norm_sum_single (p:=2) (by norm_num : 0 < (2:ENNReal).toReal) z s
    simp only [ENNReal.toReal_ofNat,Real.rpow_two] at h
    rw [h]
    exact Finset.sum_le_sum (fun j _ => pow_le_pow_left₀ (norm_nonneg _) (hz j) 2)
  have hx' : ‖x‖ ≤ Real.sqrt C := by
    have hC : 0 ≤ C := Finset.sum_nonneg (fun j _ => sq_nonneg _)
    apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt hC]
    exact hx
  have hfx : f x = C := by
    rw [show x = ∑ j ∈ s, lp.single 2 j (z j) from rfl,map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [← dualFamily_apply E]
    change g j (z j) = ‖g j‖^2
    simp [z,hy',pow_two]
  have hC : 0 ≤ C := Finset.sum_nonneg (fun j _ => sq_nonneg _)
  have H := f.le_opNorm x
  rw [hfx,Real.norm_of_nonneg hC] at H
  have H' := H.trans (mul_le_mul_of_nonneg_left hx' (norm_nonneg _))
  have hsqrt : Real.sqrt C ≤ ‖f‖ := by
    by_cases hz0 : Real.sqrt C = 0
    · rw [hz0]; exact norm_nonneg _
    · apply le_of_mul_le_mul_right _ (lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hz0))
      calc
        Real.sqrt C * Real.sqrt C = C := by nlinarith [Real.sq_sqrt hC]
        _ ≤ ‖f‖ * Real.sqrt C := H'
  have h := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt 2
  rw [Real.sq_sqrt hC] at h
  exact h

def dualFamilyLp (f : Dual ℝ (L2Sum E)) : lp (fun j => Dual ℝ (E j)) 2 :=
  ⟨dualFamily E f,memℓp_gen' (C:=‖f‖^2) (fun s => by
    simpa only [ENNReal.toReal_ofNat,Real.rpow_two] using dualFamily_partial_sq E f s)⟩

theorem dualFamilyLp_apply (f : Dual ℝ (L2Sum E)) (j : J) :
    dualFamilyLp E f j = dualFamily E f j := rfl

omit [∀ j, FiniteDimensional ℝ (E j)] in
theorem dualFamily_hasSum (f : Dual ℝ (L2Sum E)) (x : L2Sum E) :
    HasSum (fun j => dualFamily E f j (x j)) (f x) := by
  simpa only [dualFamily_apply] using
    (lp.hasSum_single (p:=2) (by norm_num : (2:ENNReal) ≠ ∞) x).map
      f.toAddMonoidHom f.continuous

omit [∀ j, FiniteDimensional ℝ (E j)] in
theorem dual_norm_le_family (f : Dual ℝ (L2Sum E))
    (C : ℝ) (hC : 0 ≤ C) (h : ∀ s : Finset J, ∑ j ∈ s, ‖dualFamily E f j‖^2 ≤ C^2) :
    ‖f‖ ≤ C := by
  apply ContinuousLinearMap.opNorm_le_bound _ hC
  intro x
  have hs := dualFamily_hasSum E f x
  have ht : Tendsto (fun s : Finset J => ‖∑ j ∈ s, dualFamily E f j (x j)‖)
      atTop (𝓝 ‖f x‖) := (continuous_norm.tendsto _).comp hs
  apply le_of_tendsto' ht
  intro s
  rw [← finiteDual_apply E s (dualFamily E f)]
  have h1 := (finiteDual E s (dualFamily E f)).le_opNorm x
  have h2 := (finiteDual_norm_le E s (dualFamily E f)).trans
    ((Real.sqrt_le_sqrt (h s)).trans_eq (Real.sqrt_sq hC))
  exact h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg x))

end
end FarmerJohnson.Bidual
#print axioms FarmerJohnson.Bidual.dualFamily_apply
#print axioms FarmerJohnson.Bidual.dualFamily_partial_sq
#print axioms FarmerJohnson.Bidual.dualFamilyLp_apply
#print axioms FarmerJohnson.Bidual.dualFamily_hasSum
#print axioms FarmerJohnson.Bidual.dual_norm_le_family
