import FarmerJohnson.CKSmoothGlue
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! An actual compactly supported smooth scalar cutoff on the real
line, with a finite global Lipschitz constant. -/
open scoped ContDiff
open Filter Topology
namespace FarmerJohnson.CK
noncomputable section

def baseCutoff (x : ℝ) : ℝ :=
  Real.smoothTransition (x+1) * Real.smoothTransition (1-x)

theorem baseCutoff_unit (x : ℝ) : 0 ≤ baseCutoff x ∧ baseCutoff x ≤ 1 := by
  exact ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
    (mul_le_mul (Real.smoothTransition.le_one _) (Real.smoothTransition.le_one _)
      (Real.smoothTransition.nonneg _) zero_le_one).trans_eq (by norm_num)⟩

theorem baseCutoff_one : baseCutoff 0 = 1 := by
  simp [baseCutoff,Real.smoothTransition.one]

theorem baseCutoff_zero_outside (x : ℝ) (hx : x ≤ -1 ∨ 1 ≤ x) : baseCutoff x = 0 := by
  rcases hx with hx|hx
  · simp [baseCutoff,Real.smoothTransition.zero_of_nonpos (show x+1 ≤ 0 by linarith)]
  · simp [baseCutoff,Real.smoothTransition.zero_of_nonpos (show 1-x ≤ 0 by linarith)]

theorem baseCutoff_smooth : ContDiff ℝ ∞ baseCutoff := by
  have h1 : ContDiff ℝ ∞ (fun x : ℝ => x+1) := contDiff_id.add contDiff_const
  have h2 : ContDiff ℝ ∞ (fun x : ℝ => 1-x) := contDiff_const.sub contDiff_id
  exact (Real.smoothTransition.contDiff.comp h1).mul (Real.smoothTransition.contDiff.comp h2)

theorem baseCutoff_tsupport : tsupport baseCutoff ⊆ Set.Icc (-1:ℝ) 1 := by
  change closure (Function.support baseCutoff) ⊆ _
  apply closure_minimal _ isClosed_Icc
  intro x hx
  by_contra h
  exact (Function.mem_support.mp hx) (baseCutoff_zero_outside x (by
    change ¬(-1 ≤ x ∧ x ≤ 1) at h
    push_neg at h
    by_cases h' : x ≤ -1
    · exact Or.inl h'
    · exact Or.inr (le_of_lt (h (by linarith)))))

theorem baseCutoff_compactSupport : HasCompactSupport baseCutoff :=
  isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) baseCutoff_tsupport

theorem baseCutoff_lipschitz_exists : ∃ D : NNReal, LipschitzWith D baseCutoff := by
  have Hc := (baseCutoff_compactSupport.fderiv ℝ).isCompact
  have hcont := (baseCutoff_smooth.continuous_fderiv (by norm_num)).norm
  obtain ⟨C,hC⟩ := (Hc.image hcont).bddAbove
  refine ⟨(max C 0).toNNReal,?_⟩
  apply lipschitzWith_of_nnnorm_fderiv_le (baseCutoff_smooth.differentiable (by norm_num))
  intro x
  have hpos : 0 ≤ max C 0 := le_max_right _ _
  change (‖fderiv ℝ baseCutoff x‖₊ : NNReal) ≤ (max C 0).toNNReal
  apply NNReal.coe_le_coe.mp
  rw [Real.coe_toNNReal _ hpos]
  by_cases hx : x ∈ tsupport (fderiv ℝ baseCutoff)
  · exact (hC ⟨x,hx,rfl⟩).trans (le_max_left _ _)
  · rw [block_zero_outside_tsupport (fderiv ℝ baseCutoff) x hx]
    simp [hpos]

end
end FarmerJohnson.CK
#print axioms FarmerJohnson.CK.baseCutoff_unit
#print axioms FarmerJohnson.CK.baseCutoff_one
#print axioms FarmerJohnson.CK.baseCutoff_zero_outside
#print axioms FarmerJohnson.CK.baseCutoff_smooth
#print axioms FarmerJohnson.CK.baseCutoff_tsupport
#print axioms FarmerJohnson.CK.baseCutoff_compactSupport
#print axioms FarmerJohnson.CK.baseCutoff_lipschitz_exists
