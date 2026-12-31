import SharpRecurrenceV11
import HypercontractiveV11
import PottsVarianceV11
namespace CyclicBH
open Finset

/-- All paper-specific work for Theorem A reduces to the sharp q-point
estimate at the BH exponents. -/
theorem optimalUniformBH_sharp_from_singleSite (q : ℕ) [NeZero q] (hq : 2 ≤ q)
    (hc : ∀ m : ℕ, 2 ≤ m →
      FiniteKernelHC
        (pottsKernel q ((2*(m:ℝ)/(m+1)-1)^(gammaPotts q)))
        (2*(m:ℝ)/(m+1)) ((q:ℝ)^(1-2/(2*(m:ℝ)/(m+1))))) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ d : ℕ in Filter.atTop,
      optimalUniformBH q d ≤ Real.exp
       (2*Real.sqrt (2*gammaPotts q)*Real.sqrt (d*Real.log d) +
        K*Real.sqrt (d/Real.log d)*Real.log (Real.log d)) := by
  apply optimalUniformBH_sharp_from_PottsHC q hq
  intro n m hm
  have hm2 : (2:ℝ) ≤ m := by exact_mod_cast hm
  let p : ℝ := 2*(m:ℝ)/(m+1)
  have hp : 1 < p := by unfold p; rw [lt_div_iff₀ (by positivity)]; linarith
  have hp2 : p ≤ 2 := by unfold p; rw [div_le_iff₀ (by positivity)]; linarith
  have hr : 0 ≤ (p-1)^gammaPotts q := Real.rpow_nonneg (by linarith) _
  have hr1 : (p-1)^gammaPotts q ≤ 1 :=
    Real.rpow_le_one (by linarith) (by linarith) (gammaPotts_pos q hq).le
  exact pottsHC_tensorize q p ((p-1)^gammaPotts q) hp.le hp2 hr hr1 (hc m hm) n

/-- Equivalent one-site variance input suffices for Theorem A. -/
theorem optimalUniformBH_sharp_from_variance (q : ℕ) [NeZero q] (hq : 2 ≤ q)
    (hc : ∀ (m : ℕ), 2 ≤ m → ∀ g : ZMod q → ℝ, (∀ y, 0 ≤ g y) →
      (uniformMean q g)^2 +
        ((2*(m:ℝ)/(m+1)-1)^(gammaPotts q))^2 * uniformVariance q g ≤
        (uniformMean q (fun y => (g y)^(2*(m:ℝ)/(m+1))))^(2/(2*(m:ℝ)/(m+1)))) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ d : ℕ in Filter.atTop,
      optimalUniformBH q d ≤ Real.exp
       (2*Real.sqrt (2*gammaPotts q)*Real.sqrt (d*Real.log d) +
        K*Real.sqrt (d/Real.log d)*Real.log (Real.log d)) := by
  apply optimalUniformBH_sharp_from_singleSite q hq
  intro m hm
  exact (pottsSingleSiteHC_iff_variance q _ _).mpr (hc m hm)

variable (q : ℕ) [NeZero q]
theorem cyclicTotalDegreeOptimal {n d : ℕ} (hd : 0 < d) (f : (Fin n → ZMod q) → ℂ)
    (hs : ∀ p, fourier (cyc q) f p ≠ 0 → ∑ i, (p i).val ≤ d) :
    (∑ p, ‖fourier (cyc q) f p‖ ^ (2*(d : ℝ)/(d+1))) ^ (2*(d : ℝ)/(d+1))⁻¹ ≤
      optimalUniformBH q d * ‖f‖ := by
  apply cyclicInteractionOptimal q hd f
  intro p h
  refine le_trans ?_ (hs p h)
  calc
    (supp p).card = ∑ _i ∈ supp p, 1 := by simp
    _ ≤ ∑ i ∈ supp p, (p i).val := by
      apply sum_le_sum
      intro i hi
      exact Nat.pos_of_ne_zero (fun he => (mem_filter.mp hi).2 ((ZMod.val_eq_zero _).mp he))
    _ ≤ ∑ i, (p i).val := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)

end CyclicBH
