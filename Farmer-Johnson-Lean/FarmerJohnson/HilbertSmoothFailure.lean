import FarmerJohnson.SmoothL1Failure

/-! An unconditional infinite-dimensional target: actual scalar ℓ₂
has nonsumming identity at every finite exponent. This uses only
finite single-coordinate vectors and the operator norm of a functional. -/
noncomputable section
open scoped BigOperators ENNReal ContDiff
namespace FarmerJohnson.HilbertFailure
open Summing LinearRecovery Mollification

abbrev RealL2 := lp (fun _ : ℕ => ℝ) 2

def basisVector (i : ℕ) : RealL2 := lp.single 2 i 1

theorem basisVector_norm (i : ℕ) : ‖basisVector i‖ = 1 := by
  rw [basisVector,lp.norm_single (by norm_num : (0:ENNReal)<2),norm_one]

theorem dual_basis_square_sum_le (k : ℕ) (L : RealL2 →L[ℝ] ℝ) (hL : ‖L‖ ≤ 1) :
    ∑ i ∈ Finset.range k, (L (basisVector i))^2 ≤ 1 := by
  classical
  let a (i : ℕ) := L (basisVector i)
  let z : RealL2 := ∑ i ∈ Finset.range k, lp.single 2 i (a i)
  let S : ℝ := ∑ i ∈ Finset.range k, (a i)^2
  have hS : 0 ≤ S := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hn : ‖z‖^2 = S := by
    have h := lp.norm_sum_single (p := 2) (by norm_num : 0 < (2:ENNReal).toReal) a (Finset.range k)
    simp only [ENNReal.toReal_ofNat,Real.rpow_two,Real.norm_eq_abs,sq_abs] at h
    exact h
  have hLz : L z = S := by
    unfold z S
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have he : lp.single 2 i (a i) = (a i) • basisVector i := by
      rw [basisVector,← lp.single_smul,smul_eq_mul,mul_one]
    rw [he,map_smul,smul_eq_mul,pow_two]
  have hSz : S ≤ ‖z‖ := by
    calc
      S = ‖L z‖ := by rw [hLz,Real.norm_of_nonneg hS]
      _ ≤ ‖L‖*‖z‖ := L.le_opNorm z
      _ ≤ ‖z‖ := mul_le_of_le_one_left (norm_nonneg _) hL
  have hzn : ‖z‖ ≤ 1 := by
    by_contra! h
    have H := mul_lt_mul_of_pos_right h (show 0 < ‖z‖ by linarith)
    nlinarith
  change S ≤ 1
  exact hSz.trans hzn

theorem weakNorm_basis_le_one (k : ℕ) (p : ℝ) (hp : 2 ≤ p) :
    weakNorm (fun i : Fin k => basisVector i) p ≤ 1 := by
  unfold weakNorm
  apply csSup_le
  · exact ⟨_,⟨⟨0,by simp⟩,rfl⟩⟩
  · rintro _ ⟨L,rfl⟩
    change (∑ i : Fin k, |L.val (basisVector i)|^p)^(1/p) ≤ 1
    have hsum : ∑ i : Fin k, |L.val (basisVector i)|^p ≤ 1 := by
      calc
        _ ≤ ∑ i : Fin k, (L.val (basisVector i))^2 := by
          apply Finset.sum_le_sum
          intro i hi
          have hnorm : |L.val (basisVector i)| ≤ 1 := by
            calc
              _ = ‖L.val (basisVector i)‖ := (Real.norm_eq_abs _).symm
              _ ≤ ‖L.val‖*‖basisVector i‖ := L.val.le_opNorm _
              _ ≤ 1 := by rw [basisVector_norm,mul_one]; exact L.property
          simpa only [Real.rpow_two,sq_abs] using
            Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg _) hnorm (by norm_num : 0 ≤ (2:ℝ)) hp
        _ ≤ 1 := by
          simpa only [Finset.sum_range] using dual_basis_square_sum_le k L.val L.property
    have hnonneg : 0 ≤ ∑ i : Fin k, |L.val (basisVector i)|^p :=
      Finset.sum_nonneg (fun _ _ => Real.rpow_nonneg (abs_nonneg _) _)
    simpa only [Real.one_rpow] using Real.rpow_le_rpow hnonneg hsum (by positivity : 0 ≤ 1/p)

theorem id_not_linearAdmissible (p C : ℝ) (hp : 2 ≤ p) (hC : 0 ≤ C) :
    ¬ LinearAdmissible (ContinuousLinearMap.id ℝ RealL2) p C := by
  intro h
  have hp' : 0 < p := by linarith
  obtain ⟨k,hk⟩ := exists_nat_gt (C^p)
  have hnum : linearNumerator (ContinuousLinearMap.id ℝ RealL2)
      (fun i : Fin k => basisVector i) p = (k:ℝ)^(1/p) := by
    unfold linearNumerator
    simp [basisVector_norm]
  have H := h k (fun i => basisVector i)
  rw [hnum] at H
  have hbound : (k:ℝ)^(1/p) ≤ C := H.trans
    (by simpa only [mul_one] using mul_le_mul_of_nonneg_left (weakNorm_basis_le_one k p hp) hC)
  have habs := Real.rpow_le_rpow (Real.rpow_nonneg (Nat.cast_nonneg k) _) hbound hp'.le
  rw [← Real.rpow_mul (Nat.cast_nonneg k),one_div_mul_cancel hp'.ne',Real.rpow_one] at habs
  exact (not_lt_of_ge habs) hk

theorem id_linearPiExtended_top (p : ℝ) (hp : 1 ≤ p) :
    linearPiExtended (ContinuousLinearMap.id ℝ RealL2) p = ⊤ := by
  by_cases h2 : 2 ≤ p
  · apply top_unique
    apply le_sInf
    rintro _ ⟨C,rfl⟩
    exact (id_not_linearAdmissible p C.val h2 C.property.1 C.property.2).elim
  · have H2 : linearPiExtended (ContinuousLinearMap.id ℝ RealL2) 2 = ⊤ := by
      apply top_unique
      apply le_sInf
      rintro _ ⟨C,rfl⟩
      exact (id_not_linearAdmissible 2 C.val (by norm_num) C.property.1 C.property.2).elim
    rw [← piLExtended_eq_linearPiExtended _ p hp]
    apply top_unique
    have H := piLExtended_exponent_mono (ContinuousLinearMap.id ℝ RealL2) p 2
      (by linarith) (by linarith)
    rwa [piLExtended_eq_linearPiExtended _ 2 (by norm_num),H2] at H

/-- Actual ℓ₁→ℓ₂ smooth contraction with relatively compact range which
is not Lipschitz p-summing for any finite p≥1. -/
theorem exists_realL1_to_realL2_smooth_all_failure :
    ∃ F : RealL1 → RealL2, ContDiff ℝ ∞ F ∧ LipschitzWith 1 F ∧
      IsCompact (closure (Set.range F)) ∧ ∀ p : ℝ, 1 ≤ p → piLExtended F p = ⊤ := by
  obtain ⟨F,hFd,hFL,hFc,hFtop⟩ :=
    exists_smooth_compact_realL1_all_exponents_failure (ContinuousLinearMap.id ℝ RealL2)
      (fun j => id_linearPiExtended_top _ (by have H : 0 ≤ (j:ℝ) := Nat.cast_nonneg _; linarith))
  exact ⟨F,hFd,hFL,hFc,fun p hp => by simpa only [ContinuousLinearMap.coe_id,Function.id_comp] using hFtop p hp⟩

#print axioms FarmerJohnson.HilbertFailure.basisVector_norm
#print axioms FarmerJohnson.HilbertFailure.dual_basis_square_sum_le
#print axioms FarmerJohnson.HilbertFailure.weakNorm_basis_le_one
#print axioms FarmerJohnson.HilbertFailure.id_not_linearAdmissible
#print axioms FarmerJohnson.HilbertFailure.id_linearPiExtended_top
#print axioms FarmerJohnson.HilbertFailure.exists_realL1_to_realL2_smooth_all_failure
end FarmerJohnson.HilbertFailure
