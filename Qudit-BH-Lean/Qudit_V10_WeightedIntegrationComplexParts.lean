/- Auxiliary facts for removing the self-adjointness assumption. -/
import Qudit_V10_WeightedIntegrationNorm
open scoped BigOperators InnerProductSpace InnerProduct
namespace QuditWeightedIntegration
open Classical QuditBlockTrace QuditVacuum62 QuditWeightedConcrete
open QuditLemma61 QuditExponentSelection
noncomputable section
set_option maxHeartbeats 1000000
variable {ν : Type*} [Fintype ν] {m r : ℕ}
local notation "W" => BW ν m r
local notation "G" => Supports ν r
local notation "ℓ²(" I ")" => lp (fun _ : I => ℂ) 2

def groupNormComplex (blk : ν → Fin r) (f : W → ℂ) (s : G) : ℝ :=
    Real.sqrt (∑ w, if wordSupport blk w = s.val then ‖pad blk f w‖^2 else 0)

theorem pad_re (blk : ν → Fin r) (f : W → ℂ) (w : W) :
    pad blk (fun w => (f w).re) w = (pad blk f w).re := by
  by_cases hv : Valid blk w <;> simp [pad,hv]

theorem pad_im (blk : ν → Fin r) (f : W → ℂ) (w : W) :
    pad blk (fun w => (f w).im) w = (pad blk f w).im := by
  by_cases hv : Valid blk w <;> simp [pad,hv]

theorem groupNormComplex_le (blk : ν → Fin r) (f : W → ℂ) (s : G) :
    groupNormComplex blk f s ≤ groupNorm blk (fun w => (f w).re) s +
      groupNorm blk (fun w => (f w).im) s := by
  have he : ∑ w : W, (if wordSupport blk w = s.val then ‖pad blk f w‖^2 else 0) =
      groupEnergy blk (fun w => (f w).re) s +
      groupEnergy blk (fun w => (f w).im) s := by
    unfold groupEnergy
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro w _
    by_cases h : wordSupport blk w = s.val
    · simp only [h,if_true,pad_re,pad_im,Complex.sq_norm,Complex.normSq_apply]
      ring
    · simp [h]
  unfold groupNormComplex groupNorm
  rw [he]
  have h1 := groupEnergy_nonneg blk (fun w => (f w).re) s
  have h2 := groupEnergy_nonneg blk (fun w => (f w).im) s
  have h3 := Real.sq_sqrt (add_nonneg h1 h2)
  have h4 := Real.sq_sqrt h1
  have h5 := Real.sq_sqrt h2
  nlinarith [Real.sqrt_nonneg (groupEnergy blk (fun w => (f w).re) s),
    Real.sqrt_nonneg (groupEnergy blk (fun w => (f w).im) s),
    Real.sqrt_nonneg (groupEnergy blk (fun w => (f w).re) s +
      groupEnergy blk (fun w => (f w).im) s),
    mul_nonneg (Real.sqrt_nonneg (groupEnergy blk (fun w => (f w).re) s))
      (Real.sqrt_nonneg (groupEnergy blk (fun w => (f w).im) s))]

theorem W_complex_le (blk : ν → Fin r) (f : W → ℂ) (hr : 0<r) :
    QuditWeights.W (fun s : G => s.val) (groupNormComplex blk f) ≤
      QuditWeights.W (fun s : G => s.val) (groupNorm blk (fun w => (f w).re)) +
      QuditWeights.W (fun s : G => s.val) (groupNorm blk (fun w => (f w).im)) := by
  let S := fun s : G => s.val
  let a := groupNormComplex blk f
  let b := groupNorm blk (fun w => (f w).re)
  let c := groupNorm blk (fun w => (f w).im)
  obtain ⟨lam,x,rho,hl,hx,hrel,hsat,hW,ho,_,_,_⟩ := QuditWeights.lemma22
    S a r hr (fun s => s.property) (fun _ => Real.sqrt_nonneg _)
  obtain ⟨lb,hb⟩ := QuditWeights.exists_minimizer S b
    (fun _ => Real.sqrt_nonneg _) (fun s => Finset.card_pos.mp (by rw [s.property]; exact hr))
  obtain ⟨lc,hc⟩ := QuditWeights.exists_minimizer S c
    (fun _ => Real.sqrt_nonneg _) (fun s => Finset.card_pos.mp (by rw [s.property]; exact hr))
  change QuditWeights.W S a ≤ QuditWeights.W S b + QuditWeights.W S c
  rw [← ho,QuditWeights.W_eq_multiplier S b lb (fun _ => Real.sqrt_nonneg _) hb,
    QuditWeights.W_eq_multiplier S c lc (fun _ => Real.sqrt_nonneg _) hc]
  calc
    QuditWeights.objective a x ≤ QuditWeights.objective b x + QuditWeights.objective c x := by
      unfold QuditWeights.objective
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro s _
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right (groupNormComplex_le blk f s) (hx.1 s)
    _ ≤ _ := add_le_add ((QuditWeights.optimum S b lb (fun _ => Real.sqrt_nonneg _) hb).1 x hx)
      ((QuditWeights.optimum S c lc (fun _ => Real.sqrt_nonneg _) hc).1 x hx)

theorem physical_tensor_selfAdjoint {κ : Type*} [Fintype κ]
    (X : Option (Fin m) → ℓ²(κ) →L[ℂ] ℓ²(κ)) (hXsa : ∀ i, (X i)† = X i)
    (s : ν → Option (Fin m)) (T : ℓ²(ν→κ) →L[ℂ] ℓ²(ν→κ))
    (hT : ∀ x y, ⟪e x,T (e y)⟫_ℂ = ∏ v, ⟪e (x v),X (s v) (e (y v))⟫_ℂ) :
    star T = T := by
  apply clm_ext_e
  intro y
  ext x
  rw [← inner_e,← inner_e]
  change ⟪e x,(T†) (e y)⟫_ℂ = _
  rw [ContinuousLinearMap.adjoint_inner_right,← inner_conj_symm,hT,hT,map_prod]
  apply Finset.prod_congr rfl
  intro v _
  rw [inner_conj_symm,← ContinuousLinearMap.adjoint_inner_right,hXsa]

theorem physical_parts_norm {κ : Type*} [Fintype κ]
    (blk : ν → Fin r) (f : W → ℂ) (T : W → ℓ²(ν→κ) →L[ℂ] ℓ²(ν→κ))
    (hT : ∀ w, Valid blk w → star (T w) = T w) :
    ‖∑ w, ((pad blk (fun w => (f w).re) w : ℝ) : ℂ) • T w‖ ≤ ‖∑ w, pad blk f w • T w‖ ∧
    ‖∑ w, ((pad blk (fun w => (f w).im) w : ℝ) : ℂ) • T w‖ ≤ ‖∑ w, pad blk f w • T w‖ := by
  let Z := ∑ w, pad blk f w • T w
  let R := ∑ w, ((pad blk (fun w => (f w).re) w : ℝ) : ℂ) • T w
  let I := ∑ w, ((pad blk (fun w => (f w).im) w : ℝ) : ℂ) • T w
  have hR : (2:ℂ) • R = Z + star Z := by
    simp only [R,Z,Finset.smul_sum,star_sum,star_smul,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro w _
    by_cases hv : Valid blk w
    · simp only [hT w hv,pad_valid _ _ _ hv,smul_smul,← add_smul]
      congr 1
      apply Complex.ext <;> simp <;> ring
    · simp [pad,hv]
  have hI : (2*Complex.I : ℂ) • I = Z - star Z := by
    simp only [I,Z,Finset.smul_sum,star_sum,star_smul,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro w _
    by_cases hv : Valid blk w
    · simp only [hT w hv,pad_valid _ _ _ hv,smul_smul,← sub_smul]
      congr 1
      apply Complex.ext <;> simp <;> ring
    · simp [pad,hv]
  have hzstar : ‖star Z‖ = ‖Z‖ := by
    rw [ContinuousLinearMap.star_eq_adjoint,LinearIsometryEquiv.norm_map]
  have h1 : ‖R‖ ≤ ‖Z‖ := calc
    ‖R‖ = ‖(1/2:ℂ) • (Z + star Z)‖ := by
      congr 1
      rw [← hR,smul_smul]
      norm_num
    _ ≤ ‖(1/2:ℂ)‖ * ‖Z + star Z‖ := ContinuousLinearMap.opNorm_smul_le _ _
    _ ≤ ‖(1/2:ℂ)‖ * (‖Z‖ + ‖star Z‖) := by gcongr; exact norm_add_le _ _
    _ = ‖Z‖ := by rw [hzstar,norm_div]; norm_num <;> ring
  have h2 : ‖I‖ ≤ ‖Z‖ := calc
    ‖I‖ = ‖(1/(2*Complex.I):ℂ) • (Z - star Z)‖ := by
      congr 1
      rw [← hI,smul_smul]
      have h : (2*Complex.I : ℂ) ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
      rw [one_div,inv_mul_cancel₀ h,one_smul]
    _ ≤ ‖(1/(2*Complex.I):ℂ)‖ * ‖Z - star Z‖ := ContinuousLinearMap.opNorm_smul_le _ _
    _ ≤ ‖(1/(2*Complex.I):ℂ)‖ * (‖Z‖ + ‖star Z‖) := by gcongr; exact norm_sub_le _ _
    _ = ‖Z‖ := by rw [hzstar,norm_div,norm_mul,Complex.norm_I]; norm_num <;> ring
  exact ⟨h1,h2⟩

/-- The complex estimate follows from its real-coefficient counterpart with
    precisely the factor two of the manuscript. -/
theorem complex_block_of_real {κ : Type*} [Fintype κ]
    (blk : ν → Fin r) (f : W → ℂ) (hr : 0<r) (K : ℝ) (hK : 0 ≤ K)
    (T : W → ℓ²(ν→κ) →L[ℂ] ℓ²(ν→κ))
    (hT : ∀ w, Valid blk w → star (T w) = T w)
    (hreal : ∀ g : W → ℝ,
      QuditWeights.W (fun s : G => s.val) (groupNorm blk g) ≤
        K * ‖∑ w, ((pad blk g w : ℝ) : ℂ) • T w‖) :
    QuditWeights.W (fun s : G => s.val) (groupNormComplex blk f) ≤
      (2*K) * ‖∑ w, pad blk f w • T w‖ := by
  obtain ⟨hre,him⟩ := physical_parts_norm blk f T hT
  calc
    _ ≤ _ := W_complex_le blk f hr
    _ ≤ K * ‖∑ w, ((pad blk (fun w => (f w).re) w : ℝ) : ℂ) • T w‖ +
        K * ‖∑ w, ((pad blk (fun w => (f w).im) w : ℝ) : ℂ) • T w‖ :=
      add_le_add (hreal _) (hreal _)
    _ ≤ K * ‖∑ w, pad blk f w • T w‖ + K * ‖∑ w, pad blk f w • T w‖ :=
      add_le_add (mul_le_mul_of_nonneg_left hre hK) (mul_le_mul_of_nonneg_left him hK)
    _ = _ := by ring

#print axioms complex_block_of_real
#print axioms W_complex_le
#print axioms physical_tensor_selfAdjoint
#print axioms physical_parts_norm
end
end QuditWeightedIntegration
