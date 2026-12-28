import FarmerJohnson.DRNormingMoments
import FarmerJohnson.DRInverseFrame
import Mathlib.LinearAlgebra.Dimension.Free

/-! Dvoretzky--Rogers from determinant-maximizing finite covariance
frames, with no geometric theorem or axiom assumed. -/
noncomputable section
open Matrix Set
open scoped BigOperators Matrix Cardinal ENNReal ContDiff
namespace FarmerJohnson.DR
open Summing LinearRecovery Mollification

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem finiteDimensional_frame [FiniteDimensional ℝ X] (n : ℕ)
    (hn : 0 < n) (hnX : Module.finrank ℝ X = n) :
    Frame (X := X) n 8 := by
  classical
  let b := Module.finBasisOfFinrankEq ℝ X hnX
  haveI : Nontrivial X := by
    obtain ⟨i⟩ : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
    exact ⟨⟨b i,0,b.ne_zero i⟩⟩
  obtain ⟨k,hk,f,hf,hnorm⟩ := finite_norming_family (X := X)
  let a (j : Fin k) (i : Fin n) : ℝ := f j (b i)
  have heval (j : Fin k) (z : Fin n → ℝ) :
      f j (b.equivFun.symm z) = a j ⬝ᵥ z := by
    have hrepr : b.equivFun.symm z = ∑ i, z i • b i := by
      apply b.equivFun.injective
      simp [Basis.equivFun_apply]
    rw [hrepr,map_sum,dotProduct]
    simp only [map_smul,smul_eq_mul,a,mul_comm]
  have hspan (z : Fin n → ℝ) (hz : z ≠ 0) : ∃ j, a j ⬝ᵥ z ≠ 0 := by
    have hnonzero : b.equivFun.symm z ≠ 0 := by
      intro h
      exact hz (b.equivFun.symm.injective (by simpa using h))
    obtain ⟨j,hj⟩ := hnorm (b.equivFun.symm z)
    refine ⟨j,?_⟩
    intro h
    rw [heval,h,abs_zero,mul_zero] at hj
    exact hnonzero (norm_eq_zero.mp (le_antisymm hj (norm_nonneg _)))
  obtain ⟨w,hw,hAp,hq⟩ := exists_max_covariance hn hk a hspan
  let A := covariance a w
  let x (i : Fin k) : X := b.equivFun.symm (A⁻¹ *ᵥ a i)
  have hdet : IsUnit A.det := isUnit_iff_ne_zero.mpr hAp.det_pos.ne'
  have htrace := inverse_covariance_trace a w hdet
  have hstrong : (n:ℝ) ≤ ∑ i, w i * ‖x i‖ := by
    rw [← htrace]
    apply Finset.sum_le_sum
    intro i hi
    apply mul_le_mul_of_nonneg_left _ (hw.1 i)
    change a i ⬝ᵥ (A⁻¹ *ᵥ a i) ≤ ‖x i‖
    rw [← heval]
    exact (le_abs_self _).trans ((f i).le_opNorm (x i) |>.trans
      (mul_le_of_le_one_left (norm_nonneg _) (hf i)))
  have hpoint (j i : Fin k) : |f j (x i)| ≤ 2*(n:ℝ) := by
    rw [show f j (x i) = a j ⬝ᵥ (A⁻¹ *ᵥ a i) from heval j _]
    exact inverse_covariance_cross_bound hn a w hw.1 hdet hq i j
  have hsym (i j : Fin k) : a j ⬝ᵥ (A⁻¹ *ᵥ a i) = a i ⬝ᵥ (A⁻¹ *ᵥ a j) := by
    rw [dotProduct_comm (a j),dotProduct_comm (a i),
      inverse_covariance_pair a w hdet i j,inverse_covariance_pair a w hdet j i]
    apply Finset.sum_congr rfl
    intro s hs
    ring
  have hsecond (j : Fin k) : ∑ i, w i * |f j (x i)|^2 ≤ 2*(n:ℝ) := by
    simp only [x,heval,sq_abs]
    simp_rw [hsym]
    exact (inverse_covariance_sq_sum a w hdet j).le.trans (hq j)
  exact frame_of_norming_family n (Nat.cast_nonneg _) w x f hnorm hw.1 hw.2 hstrong hpoint hsecond

theorem exists_frames_infiniteDimensional (hX : ¬ FiniteDimensional ℝ X) :
    ∀ n : ℕ, 0 < n → Frame (X := X) n 8 := by
  intro n hn
  have hr : Cardinal.aleph0 ≤ Module.rank ℝ X := by
    by_contra! h
    exact hX ((Module.rank_lt_aleph0_iff).mp h)
  obtain ⟨v,hv⟩ := exists_linearIndependent_of_le_rank (R := ℝ) (M := X)
    ((Cardinal.nat_lt_aleph0 n).le.trans hr)
  let W := Submodule.span ℝ (range v)
  letI : FiniteDimensional ℝ W := FiniteDimensional.span_of_finite ℝ (finite_range v)
  have hW : Module.finrank ℝ W = n := by
    simpa only [Fintype.card_fin] using finrank_span_eq_card hv
  exact frame_of_submodule W n 8 (finiteDimensional_frame n hn hW)

theorem dvoretzky_rogers (hX : ¬ FiniteDimensional ℝ X) (p : ℝ) (hp : 1 ≤ p) :
    linearPiExtended (ContinuousLinearMap.id ℝ X) p = ⊤ :=
  id_linearPiExtended_top_of_frames 8 (by norm_num) (exists_frames_infiniteDimensional hX) p hp

/-- A smooth compact-range contraction from actual scalar ℓ₁ to any
infinite-dimensional real Banach space fails every finite p-summing test. -/
theorem exists_smooth_realL1_all_failure [CompleteSpace X] (hX : ¬ FiniteDimensional ℝ X) :
    ∃ F : RealL1 → X, ContDiff ℝ ∞ F ∧ LipschitzWith 1 F ∧
      IsCompact (closure (range F)) ∧ ∀ p : ℝ, 1 ≤ p → piLExtended F p = ⊤ := by
  obtain ⟨F,hFd,hFL,hFc,hFtop⟩ :=
    exists_smooth_compact_realL1_all_exponents_failure (ContinuousLinearMap.id ℝ X)
      (fun j => dvoretzky_rogers hX _ (by have H : 0 ≤ (j:ℝ) := Nat.cast_nonneg _; linarith))
  exact ⟨F,hFd,hFL,hFc,fun p hp => by
    simpa only [ContinuousLinearMap.coe_id,Function.id_comp] using hFtop p hp⟩

#print axioms FarmerJohnson.DR.finiteDimensional_frame
#print axioms FarmerJohnson.DR.exists_frames_infiniteDimensional
#print axioms FarmerJohnson.DR.dvoretzky_rogers
#print axioms FarmerJohnson.DR.exists_smooth_realL1_all_failure
end FarmerJohnson.DR
