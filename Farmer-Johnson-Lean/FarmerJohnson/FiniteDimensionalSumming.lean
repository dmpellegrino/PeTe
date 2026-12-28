import FarmerJohnson.DRMain

/-! Finite-dimensional identities are absolutely p-summing.
Together with the verified Dvoretzky--Rogers argument this is an
exact finite/infinite-dimensional dichotomy. -/
noncomputable section
open scoped BigOperators ENNReal
namespace FarmerJohnson.DR
open LinearRecovery Summing

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem finiteDimensional_id_linearAdmissible [FiniteDimensional ℝ X]
    (p : ℝ) (hp : 1 ≤ p) :
    ∃ C : ℝ, 0 ≤ C ∧ LinearAdmissible (ContinuousLinearMap.id ℝ X) p C := by
  classical
  have hp' : 0 < p := by linarith
  by_cases hX : Nontrivial X
  · letI := hX
    obtain ⟨m,hm,f,hf,hnorm⟩ := finite_norming_family (X := X)
    refine ⟨2*(m:ℝ),by positivity,?_⟩
    intro k x
    let W := weakNorm x p
    have hW : 0 ≤ W := weakNorm_nonneg x p hp'
    have hweak (j : Fin m) : ∑ i, |f j (x i)|^p ≤ W^p := by
      have H : (∑ i, |f j (x i)|^p)^(1/p:ℝ) ≤ W :=
        le_csSup (weakValues_bddAbove x p hp') ⟨⟨f j,hf j⟩,rfl⟩
      have H' := Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _) H hp'.le
      rwa [← Real.rpow_mul (by positivity : 0 ≤ ∑ i, |f j (x i)|^p),
        one_div_mul_cancel hp'.ne',Real.rpow_one] at H'
    have hstrong : ∑ i, ‖x i‖^p ≤ (2*(m:ℝ)*W)^p := by
      calc
        _ ≤ ∑ i, (2:ℝ)^p * ∑ j, |f j (x i)|^p := by
          apply Finset.sum_le_sum
          intro i hi
          obtain ⟨j,hj⟩ := hnorm (x i)
          have H := Real.rpow_le_rpow (norm_nonneg _) hj hp'.le
          rw [Real.mul_rpow (by norm_num : (0:ℝ)≤2) (abs_nonneg _)] at H
          exact H.trans (mul_le_mul_of_nonneg_left (Finset.single_le_sum
            (fun l _ => Real.rpow_nonneg (abs_nonneg (f l (x i))) _) (Finset.mem_univ j))
            (by positivity))
        _ = (2:ℝ)^p * ∑ j, ∑ i, |f j (x i)|^p := by rw [← Finset.mul_sum,Finset.sum_comm]
        _ ≤ (2:ℝ)^p * ∑ _ : Fin m, W^p :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun j _ => hweak j)) (by positivity)
        _ = (2:ℝ)^p * ((m:ℝ)*W^p) := by simp
        _ ≤ (2:ℝ)^p * ((m:ℝ)^p * W^p) := by
          have hm' : 1 ≤ (m:ℝ) := by exact_mod_cast hm
          have H := Real.rpow_le_rpow_of_exponent_le hm' hp
          rw [Real.rpow_one] at H
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right H (Real.rpow_nonneg hW _))
            (by positivity)
        _ = _ := by rw [Real.mul_rpow (by positivity : 0 ≤ 2*(m:ℝ)) hW,
          Real.mul_rpow (by norm_num : (0:ℝ)≤2) (Nat.cast_nonneg _)]; ring
    have H := Real.rpow_le_rpow (by positivity : 0 ≤ ∑ i, ‖x i‖^p) hstrong (by positivity : 0 ≤ 1/p)
    rw [← Real.rpow_mul (by positivity : 0 ≤ 2*(m:ℝ)*W),mul_one_div_cancel hp'.ne',
      Real.rpow_one] at H
    exact H
  · letI : Subsingleton X := not_nontrivial_iff_subsingleton.mp hX
    refine ⟨0,le_rfl,?_⟩
    intro k x
    have hx : ∀ i, x i = 0 := fun _ => Subsingleton.elim _ _
    simp [linearNumerator,hx,Real.zero_rpow hp'.ne',Real.zero_rpow (by positivity : (1/p:ℝ) ≠ 0),Real.zero_rpow (inv_ne_zero hp'.ne')]

theorem finiteDimensional_id_linearPiExtended_lt_top [FiniteDimensional ℝ X]
    (p : ℝ) (hp : 1 ≤ p) : linearPiExtended (ContinuousLinearMap.id ℝ X) p < ⊤ := by
  obtain ⟨C,hC,h⟩ := finiteDimensional_id_linearAdmissible (X := X) p hp
  exact (linearPiExtended_le_of_admissible _ p C hC h).trans_lt ENNReal.ofReal_lt_top

theorem id_linearPiExtended_top_iff (p : ℝ) (hp : 1 ≤ p) :
    linearPiExtended (ContinuousLinearMap.id ℝ X) p = ⊤ ↔ ¬ FiniteDimensional ℝ X := by
  constructor
  · intro h hfd
    letI := hfd
    exact (not_lt_of_ge (le_of_eq h.symm)) (finiteDimensional_id_linearPiExtended_lt_top p hp)
  · exact fun hX => dvoretzky_rogers hX p hp

#print axioms FarmerJohnson.DR.finiteDimensional_id_linearAdmissible
#print axioms FarmerJohnson.DR.finiteDimensional_id_linearPiExtended_lt_top
#print axioms FarmerJohnson.DR.id_linearPiExtended_top_iff
end FarmerJohnson.DR
