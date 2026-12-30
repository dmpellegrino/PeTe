import DiskCapacity

noncomputable section
namespace Helson
open MeasureTheory Filter

theorem disk_sqrt_cauchy {f h : ℂ → ℝ} (hf : ∀ z, 0 ≤ f z) (hh : ∀ z, 0 ≤ h z)
    (fi : Integrable f diskArea) (hi : Integrable h diskArea) :
    (∫ z, Real.sqrt (f z) * Real.sqrt (h z) ∂diskArea)^2 ≤
      (∫ z, h z ∂diskArea) * ∫ z, f z ∂diskArea := by
  have aux {u : ℂ → ℝ} (hu : ∀ z, 0 ≤ u z) (iu : Integrable u diskArea) :
      MemLp (fun z => Real.sqrt (u z)) 2 diskArea := by
    apply (memLp_two_iff_integrable_sq
      (Real.continuous_sqrt.comp_aestronglyMeasurable iu.aestronglyMeasurable)).mpr
    simpa only [Function.comp_apply, Real.sq_sqrt (hu _)] using iu
  have hc : Real.HolderConjugate 2 2 := by rw [Real.holderConjugate_iff]; norm_num
  have hs := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := diskArea) hc
    (f := fun z => Real.sqrt (f z)) (g := fun z => Real.sqrt (h z))
    (Eventually.of_forall fun _ => Real.sqrt_nonneg _) (Eventually.of_forall fun _ => Real.sqrt_nonneg _)
    (by simpa using aux hf fi) (by simpa using aux hh hi)
  simp only [Real.rpow_two, Real.sq_sqrt (hf _), Real.sq_sqrt (hh _), ← Real.sqrt_eq_rpow] at hs
  have hn : 0 ≤ ∫ z, Real.sqrt (f z) * Real.sqrt (h z) ∂diskArea :=
    integral_nonneg fun _ => by positivity
  have hsq := pow_le_pow_left₀ hn hs 2
  rwa [mul_pow, Real.sq_sqrt (integral_nonneg hf), Real.sq_sqrt (integral_nonneg hh), mul_comm
    (∫ z, f z ∂diskArea)] at hsq

theorem energy_cauchy {g : ℂ → ℝ} (cg : ContDiff ℝ 1 g) (hg : ∀ z, 0 ≤ g z)
    {r : ℝ} (hr : 0 < r) (hb : ∀ z, g z ≤ r)
    (i0 : Integrable (fun z => if 0 < g z then tauWeight z else 0) diskArea)
    (ir : Integrable (fun z => if r ≤ g z then tauWeight z else 0) diskArea) :
    (∫ z, Real.sqrt (planeEnergy g z) * Real.sqrt (tauWeight z) ∂diskArea)^2 ≤
      (layerTail g 0 - closedTail g r) * ∫ z, planeEnergy g z ∂diskArea := by
  let h := fun z => (if 0 < g z then tauWeight z else 0) -
    (if r ≤ g z then tauWeight z else 0)
  have hn (z : ℂ) : 0 ≤ h z := by
    by_cases he : r ≤ g z
    · simp [h, he, hr.trans_le he]
    · unfold h
      rw [if_neg he, sub_zero]
      split
      · unfold tauWeight; positivity
      · exact le_rfl
  have e (z : ℂ) : Real.sqrt (planeEnergy g z) * Real.sqrt (tauWeight z) =
      Real.sqrt (planeEnergy g z) * Real.sqrt (h z) := by
    by_cases ha : 0 < g z ∧ g z < r
    · simp [h, ha.1, not_le.mpr ha.2]
    have hd : fderiv ℝ g z = 0 := by
      rcases (hg z).eq_or_lt with h0|h0
      · have hm : IsLocalMin g z := Eventually.of_forall (fun x => h0.ge.trans (hg x))
        exact hm.fderiv_eq_zero
      · have hz : r ≤ g z := le_of_not_gt (fun hc => ha ⟨h0,hc⟩)
        have hm : IsLocalMax g z := Eventually.of_forall (fun x => (hb x).trans hz)
        exact hm.fderiv_eq_zero
    simp [planeEnergy, hd]
  simp_rw [e]
  rw [layerTail, closedTail, ← integral_sub i0 ir]
  exact disk_sqrt_cauchy (fun _ => by unfold planeEnergy; positivity) hn
    (planeEnergy_integrable cg) (i0.sub ir)

#print axioms disk_sqrt_cauchy
#print axioms energy_cauchy
end Helson
