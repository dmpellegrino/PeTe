import FarmerJohnson.IntegralRadialTrace

/-! A sphere flux bound passes to arbitrarily thin radial shells. -/
open scoped BigOperators RealInnerProductSpace NNReal
open MeasureTheory
namespace FarmerJohnson.IntegralBlock
noncomputable section
variable {d : ℕ}

theorem shell_flux_approx (Φ : L2Vec d → L2Vec d) (L : ℝ≥0) (hL : LipschitzWith L Φ)
    (a e : ℝ) (he : 0 < e) (hsphere : ∀ y, ‖y‖ = 1 → a ≤ ⟪Φ y,y⟫) :
    ∃ c : ℝ, 0 ≤ c ∧ c < 1 ∧
      ∀ x, c < ‖x‖^2 → ‖x‖^2 < 1 → (a-e)*‖x‖^2 ≤ ⟪Φ x,x⟫ := by
  let M : ℝ := |a| + (L:ℝ) + 1
  have hM : 0 < M := by dsimp [M]; positivity
  let t : ℝ := min (1/2) (e/(2*M))
  have ht : 0 < t := lt_min (by norm_num) (by positivity)
  have ht1 : t ≤ 1/2 := min_le_left _ _
  have ht2 : t ≤ e/(2*M) := min_le_right _ _
  have hte : t*M ≤ e/2 := by
    have h := (le_div_iff₀ (show 0 < 2*M by positivity)).mp ht2
    have hh : t*(2*M) = 2*(t*M) := by ring
    rw [hh] at h
    apply (le_div_iff₀ (by norm_num : 0 < (2:ℝ))).mpr
    simpa only [mul_comm (t*M) 2] using h
  refine ⟨1-t, by linarith, by linarith, ?_⟩
  intro x hi ho
  let r : ℝ := ‖x‖
  have hr0 : 0 ≤ r := norm_nonneg _
  have hr1 : r ≤ 1 := by dsimp [r] at *; nlinarith
  have hrr : r^2 ≤ r := by nlinarith
  have hri : 1-t < r := by change 1-t < r^2 at hi; linarith
  have hr : 0 < r := by linarith
  let y : L2Vec d := r⁻¹ • x
  have hy : ‖y‖ = 1 := by
    dsimp [y]
    rw [norm_smul, Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr)]
    change r⁻¹*r = 1
    exact inv_mul_cancel₀ hr.ne'
  have hxry : x = r • y := by
    dsimp [y]
    rw [smul_smul,mul_inv_cancel₀ hr.ne',one_smul]
  have hxy : ‖x-y‖ = 1-r := by
    calc
      ‖x-y‖ = ‖r • y-y‖ := congrArg (fun z : L2Vec d => ‖z-y‖) hxry
      _ = ‖(r-1) • y‖ := by rw [sub_smul,one_smul]
      _ = 1-r := by rw [norm_smul,Real.norm_eq_abs,abs_of_nonpos (by linarith),hy,mul_one]; ring
  have hlip : ‖Φ y-Φ x‖ ≤ (L:ℝ)*(1-r) := by
    have h := hL.dist_le_mul y x
    rw [dist_eq_norm,dist_comm y x,dist_eq_norm,hxy] at h
    exact h
  have hinner := real_inner_le_norm (Φ y-Φ x) y
  rw [inner_sub_left,hy,mul_one] at hinner
  have hflux : a-(L:ℝ)*(1-r) ≤ ⟪Φ x,y⟫ := by
    linarith [hsphere y hy]
  have hsmall : M*(1-r) ≤ e/2 := by
    have h := mul_le_mul_of_nonneg_left (show 1-r ≤ t by linarith) hM.le
    exact h.trans ((mul_comm M t).le.trans hte)
  have hlam : (a-e)*r ≤ a-(L:ℝ)*(1-r) := by
    have hM2 : (L:ℝ)-a ≤ M := by dsimp [M]; linarith [neg_abs_le a]
    have hh := mul_le_mul_of_nonneg_right hM2 (show 0 ≤ 1-r by linarith)
    have hhalf : e/2 ≤ e*r := by
      have h := mul_le_mul_of_nonneg_left (show 1/2 ≤ r by linarith) he.le
      linarith
    have H := hh.trans (hsmall.trans hhalf)
    have HE : (a-e)*r - (a-(L:ℝ)*(1-r)) = ((L:ℝ)-a)*(1-r)-e*r := by ring
    have HS := sub_nonpos.mpr H
    rw [← HE] at HS
    exact sub_nonpos.mp HS
  have hfin := mul_le_mul_of_nonneg_left (hlam.trans hflux) hr.le
  have hinnerEq : ⟪Φ x,x⟫ = r*⟪Φ x,y⟫ := by
    calc
      ⟪Φ x,x⟫ = ⟪Φ x,r • y⟫ := congrArg (fun z : L2Vec d => ⟪Φ x,z⟫) hxry
      _ = _ := real_inner_smul_right _ _ _
  rw [hinnerEq]
  change (a-e)*r^2 ≤ _
  nlinarith

/-- Exact sphere-flux-to-trace inequality via shell cutoffs and IBP. -/
theorem smooth_unit_ball_flux_trace (Φ : L2Vec d → L2Vec d) (hΦ : ContDiff ℝ 1 Φ)
    (L : ℝ≥0) (hL : LipschitzWith L Φ) (a b : ℝ)
    (hsphere : ∀ x, ‖x‖ = 1 → a ≤ ⟪Φ x,x⟫)
    (htrace : ∀ x, ‖x‖ ≤ 1 → traceField Φ x ≤ b) : (d:ℝ)*a ≤ b := by
  let μ : Measure (L2Vec d) := Measure.addHaar
  letI : Measure.IsAddHaarMeasure μ := inferInstanceAs (Measure.IsAddHaarMeasure Measure.addHaar)
  by_contra h
  let e := ((d:ℝ)*a-b)/(2*((d:ℝ)+1))
  have he : 0 < e := div_pos (by linarith) (by positivity)
  obtain ⟨c,hc,hc',hflux⟩ := shell_flux_approx Φ L hL a e he hsphere
  have H := shell_trace_lower μ Φ hΦ c (a-e) b hc hc' hflux htrace
  have heq : e*(2*((d:ℝ)+1)) = (d:ℝ)*a-b := by
    dsimp [e]
    field_simp
  nlinarith

end
end FarmerJohnson.IntegralBlock
#print axioms FarmerJohnson.IntegralBlock.shell_flux_approx
#print axioms FarmerJohnson.IntegralBlock.smooth_unit_ball_flux_trace
