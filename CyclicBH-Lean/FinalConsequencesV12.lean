import SharpLSV12
import EndpointV11
import SharpConsequencesV11

namespace CyclicBH
open Filter Topology Finset

/-- Full complex Potts hypercontractivity in the permitted noise interval. -/
theorem sharpComplexPottsHC (q n : ℕ) [NeZero q] (hq : 2 ≤ q)
    (p ρ : ℝ) (hp : 1 < p) (hp2 : p ≤ 2) (hρ : 0 ≤ ρ)
    (hρ2 : ρ ≤ (p-1)^(gammaPotts q)) (f : (Fin n → ZMod q) → ℂ) :
    (∑ y, ‖pottsApply q ρ f y‖^2) ≤
      (Fintype.card (Fin n → ZMod q) : ℝ) *
      ((∑ y, ‖f y‖^p) / (Fintype.card (Fin n → ZMod q) : ℝ)) ^ (2/p) := by
  have hr1 := hρ2.trans
    (Real.rpow_le_one (by linarith : 0 ≤ p-1) (by linarith) (gammaPotts_pos q hq).le)
  exact pottsComplexHC q n hρ hr1 (sharpRealPottsHC q n hq p ρ hp hp2 hρ hρ2) f

/-- Corollary 3.2, unconditional normalized low-interaction estimate. -/
theorem sharpPottsLowInteraction (q n k : ℕ) [NeZero q] (hq : 2 ≤ q)
    (p : ℝ) (hp : 1 < p) (hp2 : p ≤ 2) (f : (Fin n → ZMod q) → ℂ)
    (hs : ∀ z, fourier (cyc q) f z ≠ 0 → (supp z).card ≤ k) :
    Real.sqrt ((∑ y, ‖f y‖^2) / (Fintype.card (Fin n → ZMod q) : ℝ)) ≤
      (p-1)^(-gammaPotts q*(k:ℝ)) *
      ((∑ y, ‖f y‖^p) / (Fintype.card (Fin n → ZMod q) : ℝ)) ^ (1/p) :=
  pottsLowInteraction_sharp q n k hq hp hp2
    (grossPottsHC_from_LSI q n hq (positivePottsLSI_sharp q hq) p hp hp2) f hs

/-- Proposition 4.6, unconditional exact coarse estimate. -/
theorem optimalUniformBH_endpointRecurrence (q d : ℕ) [NeZero q] (hq : 2 ≤ q) (hd : 1 ≤ d) :
    optimalUniformBH q d ≤ optimalUniformBH q 1 *
      (2:ℝ)^(3*gammaPotts q*((d:ℝ)-1)) * (Nat.choose (2*d) 2:ℝ) :=
  optimalEndpointRecurrence q d hq hd
    (fun n => grossPottsHC_from_LSI q n hq (positivePottsLSI_sharp q hq) (3/2)
      (by norm_num) (by norm_num))

/-- Corollary 1.1, in its dimension-free total-degree Fourier form. -/
theorem cyclicBH_Corollary_1_1 (q : ℕ) [NeZero q] (hq : 2 ≤ q) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ d : ℕ in atTop,
      ∀ (n : ℕ) (f : (Fin n → ZMod q) → ℂ),
      (∀ p, fourier (cyc q) f p ≠ 0 → ∑ i, (p i).val ≤ d) →
      (∑ p, ‖fourier (cyc q) f p‖ ^ (2*(d:ℝ)/(d+1))) ^ (2*(d:ℝ)/(d+1))⁻¹ ≤
        Real.exp (2*Real.sqrt (2*gammaPotts q)*Real.sqrt (d*Real.log d) +
          K*Real.sqrt (d/Real.log d)*Real.log (Real.log d)) * ‖f‖ := by
  obtain ⟨K,hK,hA⟩ := cyclicBH_TheoremA q hq
  refine ⟨K,hK,?_⟩
  filter_upwards [hA,eventually_gt_atTop (0:ℕ)] with d hd hd0
  intro n f hs
  exact (cyclicTotalDegreeOptimal q hd0 f hs).trans (mul_le_mul_of_nonneg_right hd (norm_nonneg _))

end CyclicBH
