import GrossV12

namespace CyclicBH
open Finset

lemma uniformVariance_nonneg (q : ℕ) [NeZero q] (g : ZMod q → ℝ) :
    0 ≤ uniformVariance q g := by
  rw [← uniformCovariance_self, ← uniformCovariance_pairwise]
  exact div_nonneg (sum_nonneg fun x _ => sum_nonneg fun y _ => mul_self_nonneg _) (by positivity)

/-- Proposition 3.1 throughout the permitted noise interval, still with the
single-site sharp log-Sobolev inequality as the only analytic input. -/
theorem grossPottsHC_from_LSI_le (q n : ℕ) [NeZero q] (hq : 2 ≤ q)
    (hLSI : PositivePottsLSI q (gammaPotts q)) (p ρ : ℝ) (hp : 1 < p) (hp2 : p ≤ 2)
    (hρ : 0 ≤ ρ) (hρ2 : ρ ≤ (p-1)^(gammaPotts q)) :
    RealPottsHC q n p ρ := by
  have hγ := gammaPotts_pos q hq
  have hb : 0 < p-1 := by linarith
  have hρ1 := hρ2.trans (Real.rpow_le_one hb.le (by linarith) hγ.le)
  apply pottsHC_tensorize q p ρ hp.le hp2 hρ hρ1
  apply (pottsSingleSiteHC_iff_variance q p ρ).2
  intro g hg
  have hs := (pottsSingleSiteHC_iff_variance q p _).1 (grossSingleSiteHC q _ hγ hLSI p hp hp2) g hg
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hρ hρ2 2)
    (uniformVariance_nonneg q g))).trans hs

end CyclicBH
#print axioms CyclicBH.uniformVariance_nonneg
#print axioms CyclicBH.grossPottsHC_from_LSI_le
