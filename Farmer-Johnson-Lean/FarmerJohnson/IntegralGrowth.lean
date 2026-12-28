import FarmerJohnson.IntegralGlobalCotype
namespace FarmerJohnson.IntegralBlock
noncomputable section
/-- Quantitative rearrangement of the divergence/trace inequality.
The divergence estimate itself is the explicit hypothesis. -/
theorem extension_growth_from_divergence (d : ℕ) (hd : 16 ≤ d)
    (K L : ℝ) (hK : 0 ≤ K)
    (h : ∀ ε : ℝ, 0 < ε →
      1-(L+1)*(Real.sqrt (Real.sqrt d))⁻¹-ε ≤
        2*K*L / ((Real.sqrt (Real.sqrt d))⁻¹ * Real.sqrt d)) :
    Real.sqrt (Real.sqrt d) / (2+4*K) ≤ L := by
  let t : ℝ := Real.sqrt (Real.sqrt d)
  have ht : 2 ≤ t := by
    unfold t
    have hh : (16:ℝ) ≤ d := by exact_mod_cast hd
    have h1 := Real.sqrt_le_sqrt hh
    have h2 := Real.sqrt_le_sqrt h1
    norm_num at h2 ⊢
    exact h2
  have ht0 : 0 < t := by linarith
  have ht2 : t^2 = Real.sqrt d := Real.sq_sqrt (Real.sqrt_nonneg _)
  have h0 (ε : ℝ) (hε : 0 < ε) :
      1-(L+1)/t-ε ≤ 2*K*L/t := by
    have hh := h ε hε
    change 1-(L+1)*t⁻¹-ε ≤ 2*K*L / (t⁻¹ * Real.sqrt d) at hh
    rw [← ht2] at hh
    have he : t⁻¹ * t^2 = t := by field_simp; ring
    rw [he] at hh
    simpa only [div_eq_mul_inv] using hh
  have h1 : 1-(L+1)/t ≤ 2*K*L/t := by
    by_contra hbad
    have hbad' := lt_of_not_ge hbad
    let ε := (1-(L+1)/t-2*K*L/t)/2
    have hε : 0 < ε := by dsimp [ε]; linarith [hbad']
    have hh := h0 ε hε
    dsimp [ε] at hh
    linarith [hbad']
  have h2 := mul_le_mul_of_nonneg_right h1 ht0.le
  have he1 : (1-(L+1)/t)*t = t-(L+1) := by field_simp
  have he2 : (2*K*L/t)*t = 2*K*L := by field_simp
  rw [he1,he2] at h2
  apply (div_le_iff₀ (by linarith : 0 < 2+4*K)).2
  nlinarith
end
end FarmerJohnson.IntegralBlock
#print axioms FarmerJohnson.IntegralBlock.extension_growth_from_divergence
