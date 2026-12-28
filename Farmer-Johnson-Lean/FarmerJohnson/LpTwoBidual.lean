import FarmerJohnson.LpTwoDual

/-! Construct the contractive inverse of the canonical double-dual
inclusion for the ℓ₂ sum of finite-dimensional real normed spaces.
The construction only uses finite norming dual families and their uniform
Cauchy–Schwarz bound, not an assumed reflexivity instance. -/
open scoped BigOperators ENNReal NNReal
namespace FarmerJohnson.Bidual
open NormedSpace
noncomputable section

variable {J : Type*} (E : J → Type*) [∀ j, NormedAddCommGroup (E j)]
  [∀ j, NormedSpace ℝ (E j)] [∀ j, FiniteDimensional ℝ (E j)]

abbrev L2Bidual := Dual ℝ (Dual ℝ (L2Sum E))

def recoverCoord (φ : L2Bidual E) (j : J) : E j :=
  (bidualEquiv (E j)).symm (φ.comp (dualCoord E j))

theorem recoverCoord_eval (φ : L2Bidual E) (j : J) (f : Dual ℝ (E j)) :
    f (recoverCoord E φ j) = φ (dualCoord E j f) :=
  bidualInverse_apply (E j) _ f

omit [∀ j, FiniteDimensional ℝ (E j)] in
theorem exists_norming_le_one (j : J) (x : E j) :
    ∃ f : Dual ℝ (E j), ‖f‖ ≤ 1 ∧ f x = ‖x‖ := by
  by_cases hx : x = 0
  · exact ⟨0,by simp,by simp [hx]⟩
  · obtain ⟨f,hf,he⟩ := exists_dual_vector ℝ x hx
    exact ⟨f,hf.le,he⟩

theorem recoverCoord_partial_sq (φ : L2Bidual E) (s : Finset J) :
    ∑ j ∈ s, ‖recoverCoord E φ j‖^2 ≤ ‖φ‖^2 := by
  classical
  let y (j : J) := recoverCoord E φ j
  choose f hf he using fun j => exists_norming_le_one E j (y j)
  let g (j : J) : Dual ℝ (E j) := ‖y j‖ • f j
  let C : ℝ := ∑ j ∈ s, ‖y j‖^2
  have hgn : ∀ j, ‖g j‖ ≤ ‖y j‖ := by
    intro j
    calc
      ‖g j‖ ≤ ‖(‖y j‖ : ℝ)‖ * ‖f j‖ := norm_smul_le ‖y j‖ (f j)
      _ = ‖y j‖ * ‖f j‖ := by rw [Real.norm_of_nonneg (norm_nonneg _)]
      _ ≤ ‖y j‖ := (mul_le_mul_of_nonneg_left (hf j) (norm_nonneg _)).trans_eq (mul_one _)
  have hgs : ∑ j ∈ s, ‖g j‖^2 ≤ C :=
    Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) (hgn j) 2
  have hΦ : φ (finiteDual E s g) = C := by
    rw [finiteDual,map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [← recoverCoord_eval E]
    change g j (y j) = ‖y j‖^2
    simp [g,he,pow_two]
  have hC : 0 ≤ C := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h := φ.le_opNorm (finiteDual E s g)
  rw [hΦ,Real.norm_of_nonneg hC] at h
  have h' := mul_le_mul_of_nonneg_left (finiteDual_norm_le E s g) (norm_nonneg φ)
  have h'' := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hgs) (norm_nonneg φ)
  have hmain : C ≤ ‖φ‖ * Real.sqrt C := h.trans (h'.trans h'')
  have hs : 0 ≤ Real.sqrt C := Real.sqrt_nonneg _
  have hsq := Real.sq_sqrt hC
  have hle : Real.sqrt C ≤ ‖φ‖ := by
    by_cases hz : Real.sqrt C = 0
    · rw [hz]; exact norm_nonneg _
    · apply le_of_mul_le_mul_right _ (lt_of_le_of_ne hs (Ne.symm hz))
      calc
        Real.sqrt C * Real.sqrt C = C := by nlinarith
        _ ≤ ‖φ‖ * Real.sqrt C := hmain
  have h := pow_le_pow_left₀ hs hle 2
  rw [hsq] at h
  exact h


def recover (φ : L2Bidual E) : L2Sum E :=
  ⟨recoverCoord E φ, memℓp_gen' (C := ‖φ‖^2) (fun s => by
    simpa only [ENNReal.toReal_ofNat,Real.rpow_two] using recoverCoord_partial_sq E φ s)⟩

theorem recover_apply (φ : L2Bidual E) (j : J) :
    recover E φ j = recoverCoord E φ j := rfl

theorem recover_norm_le (φ : L2Bidual E) : ‖recover E φ‖ ≤ ‖φ‖ := by
  apply lp.norm_le_of_forall_sum_le (by norm_num : 0 < (2:ENNReal).toReal) (norm_nonneg _)
  intro s
  simpa only [recover_apply,ENNReal.toReal_ofNat,Real.rpow_two] using recoverCoord_partial_sq E φ s

theorem recover_add (φ ψ : L2Bidual E) :
    recover E (φ+ψ) = recover E φ + recover E ψ := by
  ext j
  simp only [recover_apply,lp.coeFn_add,Pi.add_apply,recoverCoord]
  rw [← map_add]
  congr

theorem recover_smul (r : ℝ) (φ : L2Bidual E) :
    recover E (r • φ) = r • recover E φ := by
  ext j
  simp only [recover_apply,lp.coeFn_smul,Pi.smul_apply,recoverCoord]
  rw [← map_smul]
  congr

def recoverLinear : L2Bidual E →ₗ[ℝ] L2Sum E where
  toFun := recover E
  map_add' := recover_add E
  map_smul' := recover_smul E

def retract : L2Bidual E →L[ℝ] L2Sum E :=
  (recoverLinear E).mkContinuous 1 (fun φ => by
    change ‖recover E φ‖ ≤ 1*‖φ‖
    rw [one_mul]
    exact recover_norm_le E φ)

theorem retract_norm_le : ‖retract E‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro φ
  change ‖recover E φ‖ ≤ 1*‖φ‖
  rw [one_mul]
  exact recover_norm_le E φ

theorem retract_lipschitz : LipschitzWith 1 (retract E) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [NNReal.coe_one,one_mul,dist_eq_norm,dist_eq_norm,← map_sub]
  exact recover_norm_le E (x-y)

theorem retract_left_inverse (x : L2Sum E) :
    retract E (inclusionInDoubleDual ℝ (L2Sum E) x) = x := by
  apply Subtype.ext
  funext j
  change recoverCoord E (inclusionInDoubleDual ℝ (L2Sum E) x) j = x j
  apply (eq_iff_forall_dual_eq ℝ).mpr
  intro f
  rw [recoverCoord_eval, dual_def,dualCoord_apply]

end
end FarmerJohnson.Bidual
#print axioms FarmerJohnson.Bidual.recoverCoord_eval
#print axioms FarmerJohnson.Bidual.exists_norming_le_one
#print axioms FarmerJohnson.Bidual.recoverCoord_partial_sq
#print axioms FarmerJohnson.Bidual.recover_apply
#print axioms FarmerJohnson.Bidual.recover_norm_le
#print axioms FarmerJohnson.Bidual.recover_add
#print axioms FarmerJohnson.Bidual.recover_smul
#print axioms FarmerJohnson.Bidual.retract_norm_le
#print axioms FarmerJohnson.Bidual.retract_lipschitz
#print axioms FarmerJohnson.Bidual.retract_left_inverse
