import DiskCapacity

noncomputable section
namespace Helson
open Filter

theorem ramp_energy {g : ℂ → ℝ} (cg : ContDiff ℝ 1 g) {γ : ℝ → ℝ} (hc : ContDiff ℝ 1 γ)
    (hd : ∀ x, 0 ≤ deriv γ x ∧ deriv γ x ≤ 1) {a b r : ℝ}
    (hl : ∀ x, x ≤ a → γ x = 0) (hh : ∀ x, b ≤ x → γ x = r) (hr : 0 < r) (z : ℂ) :
    Real.sqrt (planeEnergy (fun w => γ (g w) / r) z) ≤
      if a < g z ∧ g z ≤ b then Real.sqrt (planeEnergy g z) / r else 0 := by
  have df := (cg.differentiable le_rfl z).hasFDerivAt
  have dγ := (hc.differentiable le_rfl (g z)).hasDerivAt
  have de : fderiv ℝ (fun w => γ (g w) / r) z =
      (deriv γ (g z) / r) • fderiv ℝ g z :=
    ((dγ.div_const r).comp_hasFDerivAt z df).fderiv
  have he : planeEnergy (fun w => γ (g w) / r) z =
      (deriv γ (g z) / r)^2 * planeEnergy g z := by
    simp only [planeEnergy, de, ContinuousLinearMap.smul_apply, smul_eq_mul, mul_pow, mul_add]
  rw [he, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (div_nonneg (hd _).1 hr.le)]
  split_ifs with hz
  · rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_left (Real.sqrt_nonneg _) (hd _).2) hr.le
  have hm := monotone_of_deriv_nonneg (hc.differentiable le_rfl) (fun x => (hd x).1)
  have hzero : deriv γ (g z) = 0 := by
    rcases le_or_gt (g z) a with ha|ha
    · have hmin : IsLocalMin γ (g z) := by
        refine Eventually.of_forall fun x => ?_
        rcases le_total (g z) x with h|h
        · exact hm h
        · rw [hl _ ha, hl _ (h.trans ha)]
      exact hmin.deriv_eq_zero
    · have hb : b ≤ g z := le_of_not_ge fun h => hz ⟨ha,h⟩
      have hmax : IsLocalMax γ (g z) := by
        refine Eventually.of_forall fun x => ?_
        rcases le_total x (g z) with h|h
        · exact hm h
        · rw [hh _ hb, hh _ (hb.trans h)]
      exact hmax.deriv_eq_zero
  simp [hzero]

#print axioms ramp_energy
end Helson
