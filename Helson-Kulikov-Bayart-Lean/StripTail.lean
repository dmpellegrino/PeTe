import StripSmooth
noncomputable section
namespace Helson
open Real Set MeasureTheory intervalIntegral

theorem strip_hit {K : Set (ℝ × ℝ)} (hk : IsPreconnected K)
    {l u a b p q : ℝ} (ha : (a,p) ∈ K) (hb : (b,q) ∈ K)
    (hw : ∀ z ∈ K, z.2 ∈ Icc l u) {f : ℝ → ℝ → ℝ}
    (hf : ∀ z ∈ K, 1 ≤ f z.1 z.2) :
    ∀ y ∈ Ioo a b, ∃ t ∈ Icc l u, 1 ≤ f y t := by
  intro y hy
  obtain ⟨z,hz,rfl⟩ := hk.intermediate_value ha hb continuous_fst.continuousOn
    (show y ∈ Icc a b from Ioo_subset_Icc_self hy)
  exact ⟨z.2,hw z hz,hf z hz⟩

theorem strip_positive {f : ℝ → ℝ → ℝ} {l u c a : ℝ} (hl : l ≤ u) (hc : c ≤ a)
    (hf : ∀ y x, 0 ≤ f y x) : 0 ≤ stripArea l u c a f := by
  apply intervalIntegral.integral_nonneg hc
  exact fun y _ => div_nonneg (intervalIntegral.integral_nonneg hl (fun x _ => hf y x))
    (sq_nonneg _)

theorem strip_tail {f : ℝ → ℝ → ℝ} {l u b d : ℝ} (hl : l ≤ u) (hb : 0 < b)
    (hd : b ≤ d) (cf : Continuous f.uncurry) (hf : ∀ y x, f y x ≤ 1) :
    stripArea l u b d f ≤ (d-b)*((u-l)/b^2) := by
  have cm := continuous_parametric_intervalIntegral_of_continuous' (μ := volume) cf l u
  have im : IntervalIntegrable (fun y => (∫ x in l..u, f y x)/y^2) volume b d := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hd]
    exact cm.continuousOn.div (by fun_prop) (fun y hy => pow_ne_zero _ (hb.trans_le hy.1).ne')
  have h := integral_mono_on hd im (_root_.intervalIntegrable_const (c := (u-l)/b^2)) (by
    intro y hy
    have h₁ := integral_mono_on (μ := volume) hl ((strip_section cf y).intervalIntegrable l u)
      (_root_.intervalIntegrable_const (c := (1:ℝ))) (fun x _ => hf y x)
    rw [intervalIntegral.integral_const,smul_eq_mul,mul_one] at h₁
    exact (div_le_div_of_nonneg_right h₁ (sq_nonneg y)).trans
      (div_le_div_of_nonneg_left (sub_nonneg.mpr hl) (by positivity)
        (pow_le_pow_left₀ hb.le hy.1 2)))
  rw [intervalIntegral.integral_const,smul_eq_mul] at h
  exact h

#print axioms strip_hit
#print axioms strip_positive
#print axioms strip_tail
end Helson
