import RosMain
open Real RosComplex
open scoped ENNReal
namespace RosJSCalc
lemma split {n N w p A : ℝ} (hn : 0 < n) (hN : 0 ≤ N) (hw : 0 ≤ w) (ha : 0 < A)
    (h : w^p*n^(p/2) ≤ A*(√(N*n)+N*w^p)) :
    min (1/(2*A)^2) (1/(2*A)) * min (w^(2*p)*n^(p-1)) (n^(p/2)) ≤ N := by
  have hx : (w^p*n^(p/2))^2 = (w^(2*p)*n^(p-1))*n := by
    rw [mul_pow, ← Real.rpow_mul_natCast hw, ← Real.rpow_mul_natCast hn.le,
      mul_assoc, ← Real.rpow_add_one hn.ne']
    push_cast
    rw [show p*2=2*p by ring, show p/2*2=p by ring, sub_add_cancel]
  have hv : 0 ≤ w^(2*p)*n^(p-1) := by positivity
  by_cases hh : w^p*n^(p/2) ≤ 2*A*√(N*n)
  · have ht := pow_le_pow_left₀ (show 0 ≤ w^p*n^(p/2) by positivity) hh 2
    rw [hx,mul_pow,Real.sq_sqrt (by positivity),← mul_assoc] at ht
    have hh' := le_of_mul_le_mul_right ht hn
    apply le_trans (mul_le_mul (min_le_left _ _) (min_le_left _ _) (le_min hv (by positivity)) (by positivity))
    rw [one_div, inv_mul_le_iff₀ (by positivity)]
    exact hh'
  · have hw' : 0 < w^p := by
      by_contra! h0
      exact hh ((mul_nonpos_of_nonpos_of_nonneg h0 (by positivity)).trans (by positivity))
    have ht : n^(p/2) ≤ 2*A*N := by
      apply le_of_mul_le_mul_left _ hw'
      nlinarith
    apply le_trans (mul_le_mul (min_le_right _ _) (min_le_right _ _) (le_min hv (by positivity)) (by positivity))
    rw [one_div, inv_mul_le_iff₀ (by positivity)]
    exact ht

lemma scaled {p : ℝ≥0∞} [Fact (1 ≤ p)] {n : ℕ} {a : ℝ} (ha : 0 < a) (x : Fin n → ℝ) :
    lp p (a⁻¹ • x) = a⁻¹ * lp p x := by
  change ‖a⁻¹ • (WithLp.equiv p (Fin n → ℝ)).symm x‖ = _
  rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr ha).le]
  rfl

lemma normalize {p : ℝ≥0∞} [Fact (1 ≤ p)] {n N : ℕ} {w D : ℝ}
    (h : RosMain.Fits p ℝ n N w D) :
    ∃ T : (Fin n → ℝ) →ₗ[ℝ] (Fin N → ℝ), ∀ x,
      ros p w x ≤ lp p (T x) ∧ lp p (T x) ≤ D * ros p w x := by
  obtain ⟨a,ha,T,hT⟩ := h
  refine ⟨a⁻¹ • T, ?_⟩
  intro x
  rw [LinearMap.smul_apply,scaled ha,le_inv_mul_iff₀ ha,inv_mul_le_iff₀ ha,← mul_assoc]
  exact hT x
end RosJSCalc
