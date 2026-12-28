import FarmerJohnson.FiniteDimensionalSumming

/-! Finite-dimensional source or target forces summability of every
Lipschitz map, and smooth compact failure transfers through any
contractive linear retraction onto scalar ℓ₁. -/
noncomputable section
open scoped BigOperators ENNReal ContDiff NNReal
namespace FarmerJohnson.DR
open LinearRecovery Summing

variable {A B D : Type*} [PseudoMetricSpace A] [PseudoMetricSpace B] [PseudoMetricSpace D]

theorem admissible_of_scaled_distance (S : A → B) (T : A → D) (a p C : ℝ)
    (ha : 0 ≤ a) (hp : 0 < p)
    (hd : ∀ x y, dist (S x) (S y) ≤ a*dist (T x) (T y))
    (hT : Admissible T p C) : Admissible S p (a*C) := by
  intro k u v w hw
  have hsum : poweredNumerator S u v w p ≤ a^p * poweredNumerator T u v w p := by
    unfold poweredNumerator
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    calc
      _ ≤ w i * (a*dist (T (u i)) (T (v i)))^p :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg (hd _ _) hp.le) (hw i)
      _ = _ := by
        change w i * (a*dist (T (u i)) (T (v i)))^p = a^p * (w i * dist (T (u i)) (T (v i))^p)
        rw [Real.mul_rpow ha dist_nonneg]
        ring
  have hnonnegS : 0 ≤ poweredNumerator S u v w p := by
    unfold poweredNumerator
    exact Finset.sum_nonneg (fun i _ => mul_nonneg (hw i) (Real.rpow_nonneg dist_nonneg _))
  have hnonneg : 0 ≤ poweredNumerator T u v w p := by
    unfold poweredNumerator
    exact Finset.sum_nonneg (fun i _ => mul_nonneg (hw i) (Real.rpow_nonneg dist_nonneg _))
  have hN := Real.rpow_le_rpow hnonnegS hsum (by positivity : 0 ≤ 1/p)
  rw [Real.mul_rpow (Real.rpow_nonneg ha _) hnonneg,← Real.rpow_mul ha,
    mul_one_div_cancel hp.ne',Real.rpow_one] at hN
  have H := hT k u v w hw
  change Real.rpow (poweredNumerator S u v w p) (1/p) ≤
    (a*C)*ordinaryDenominator u v w p
  exact hN.trans (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left H ha)

variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

theorem summing_of_finiteDimensional_source [FiniteDimensional ℝ X]
    (T : X → B) (L : ℝ≥0) (hT : LipschitzWith L T) (p : ℝ) (hp : 1 ≤ p) :
    IsLipschitzPSumming T p := by
  obtain ⟨C,hC,hA⟩ := finiteDimensional_id_linearAdmissible (X := X) p hp
  have hp' : 0 < p := by linarith
  have hid : Admissible (fun x : X => x) p C :=
    admissible_of_linear (ContinuousLinearMap.id ℝ X) p C hp' hC hA id LipschitzWith.id
  exact ⟨(L:ℝ)*C,mul_nonneg L.coe_nonneg hC,
    admissible_of_scaled_distance T (fun x : X => x) L p C L.coe_nonneg hp' hT.dist_le_mul hid⟩

theorem summing_of_finiteDimensional_target [FiniteDimensional ℝ Y]
    (T : A → Y) (L : ℝ≥0) (hT : LipschitzWith L T) (p : ℝ) (hp : 1 ≤ p) :
    IsLipschitzPSumming T p := by
  obtain ⟨C,hC,hA⟩ := finiteDimensional_id_linearAdmissible (X := Y) p hp
  have hp' : 0 < p := by linarith
  let a := (L:ℝ)+1
  have ha : 0 < a := by dsimp [a]; positivity
  let F := fun x => a⁻¹ • T x
  have hF : LipschitzWith 1 F := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [NNReal.coe_one,one_mul]
    change dist (a⁻¹ • T x) (a⁻¹ • T y) ≤ dist x y
    rw [dist_eq_norm,← smul_sub,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr ha.le),← dist_eq_norm]
    calc
      _ ≤ a⁻¹ * ((L:ℝ)*dist x y) := mul_le_mul_of_nonneg_left (hT.dist_le_mul _ _) (inv_nonneg.mpr ha.le)
      _ = (a⁻¹*(L:ℝ))*dist x y := by ring
      _ ≤ _ := by
        have H : a⁻¹ * (L:ℝ) ≤ 1 := by
          rw [mul_comm,← div_eq_mul_inv,div_le_iff₀ ha,one_mul]
          dsimp [a]; linarith
        exact mul_le_of_le_one_left dist_nonneg H
  have hFC : Admissible F p C :=
    admissible_of_linear (ContinuousLinearMap.id ℝ Y) p C hp' hC hA F hF
  refine ⟨a*C,mul_nonneg ha.le hC,admissible_of_scaled_distance T F a p C ha.le hp' ?_ hFC⟩
  intro x y
  change dist (T x) (T y) ≤ a*dist (a⁻¹ • T x) (a⁻¹ • T y)
  rw [dist_eq_norm (a⁻¹ • T x),← smul_sub,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr ha.le),
    ← dist_eq_norm,← mul_assoc,mul_inv_cancel₀ ha.ne',one_mul]

theorem piLExtended_retract (R : Z →L[ℝ] RealL1) (J : RealL1 →L[ℝ] Z)
    (hR : LipschitzWith 1 R) (hJ : LipschitzWith 1 J) (hRJ : ∀ x, R (J x) = x)
    (F : RealL1 → B) (p : ℝ) (hp : 0 < p) :
    piLExtended (F ∘ R) p = piLExtended F p := by
  apply le_antisymm (piLExtended_precompose F R hR p hp)
  have H := piLExtended_precompose (F ∘ R) J hJ p hp
  have heq : (F ∘ R) ∘ J = F := funext (fun x => by simp only [Function.comp_apply,hRJ])
  rwa [heq] at H

theorem exists_smooth_compact_failure_of_L1_retract [CompleteSpace Y]
    (R : Z →L[ℝ] RealL1) (J : RealL1 →L[ℝ] Z)
    (hR : LipschitzWith 1 R) (hJ : LipschitzWith 1 J) (hRJ : ∀ x, R (J x) = x)
    (hY : ¬ FiniteDimensional ℝ Y) :
    ∃ F : Z → Y, ContDiff ℝ ∞ F ∧ LipschitzWith 1 F ∧
      IsCompact (closure (Set.range F)) ∧ ∀ p : ℝ, 1 ≤ p → piLExtended F p = ⊤ := by
  obtain ⟨F,hFd,hFL,hFc,hFtop⟩ := exists_smooth_realL1_all_failure hY
  have hsurj : Function.Surjective R := fun x => ⟨J x,hRJ x⟩
  have heq : Set.range (F ∘ R) = Set.range F := Function.Surjective.range_comp hsurj F
  refine ⟨F ∘ R,hFd.comp R.contDiff,by simpa only [one_mul] using hFL.comp hR,?_,?_⟩
  · rwa [heq]
  · intro p hp
    rw [piLExtended_retract R J hR hJ hRJ F p (by linarith),hFtop p hp]

#print axioms FarmerJohnson.DR.admissible_of_scaled_distance
#print axioms FarmerJohnson.DR.summing_of_finiteDimensional_source
#print axioms FarmerJohnson.DR.summing_of_finiteDimensional_target
#print axioms FarmerJohnson.DR.piLExtended_retract
#print axioms FarmerJohnson.DR.exists_smooth_compact_failure_of_L1_retract
end FarmerJohnson.DR
