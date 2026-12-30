import Helson

noncomputable section
namespace Helson
open MeasureTheory

/-- A monotone C¹ truncation whose derivative lies in the unit interval. -/
theorem exists_ramp {a b r : ℝ} (hab : a < b) (hr : 0 < r) (hrb : r < b-a) :
    ∃ γ : ℝ → ℝ, ContDiff ℝ 1 γ ∧ (∀ x, 0 ≤ γ x ∧ γ x ≤ b-a) ∧
      (∀ x, 0 ≤ deriv γ x ∧ deriv γ x ≤ 1) ∧
      (∀ x, x ≤ a → γ x = 0) ∧ (∀ x, b ≤ x → γ x = r) := by
  let d := (b-a-r)/2
  have hd : 0 < d := by unfold d; linarith
  have hp : a+d ≤ b-d := by unfold d; linarith
  let f := fun x => min 1 (max 0 (min ((x-a)/d) ((b-x)/d)))
  have cf : Continuous f := by unfold f; fun_prop
  have h0 (x) : 0 ≤ f x := le_min zero_le_one (le_max_left _ _)
  have h1 (x) : f x ≤ 1 := min_le_left _ _
  let A := ∫ t in a..b, f t
  have hA : r ≤ A := by
    calc
      _ = ∫ _t in (a+d)..(b-d), (1:ℝ) := by
        rw [intervalIntegral.integral_const, smul_eq_mul, mul_one]
        unfold d
        ring
      _ = ∫ t in (a+d)..(b-d), f t := by
        apply intervalIntegral.integral_congr
        rw [Set.uIcc_of_le hp]
        intro t ht
        have hleft : 1 ≤ (t-a)/d := (one_le_div hd).mpr (by linarith [ht.1])
        have hright : 1 ≤ (b-t)/d := (one_le_div hd).mpr (by linarith [ht.2])
        exact (min_eq_left ((le_min hleft hright).trans (le_max_right 0 _))).symm
      _ ≤ A := intervalIntegral.integral_mono_interval (by linarith) hp (by linarith)
        (Filter.Eventually.of_forall h0) (cf.intervalIntegrable _ _)
  have hpos := hr.trans_le hA
  let γ := fun x => r/A * ∫ t in a..x, f t
  have hder (x : ℝ) : HasDerivAt γ (r/A * f x) x :=
    (cf.integral_hasStrictDerivAt a x).hasDerivAt.const_mul (r/A)
  have hγ : Differentiable ℝ γ := fun x => (hder x).differentiableAt
  have hderiv : deriv γ = fun x => r/A * f x := funext fun x => (hder x).deriv
  have hc : ContDiff ℝ 1 γ := by
    rw [contDiff_one_iff_deriv, hderiv]
    exact ⟨hγ, continuous_const.mul cf⟩
  have hb (x : ℝ) : 0 ≤ deriv γ x ∧ deriv γ x ≤ 1 := by
    rw [hderiv]
    exact ⟨mul_nonneg (by positivity) (h0 x),
      mul_le_one₀ (div_le_one_of_le₀ hA hpos.le) (h0 x) (h1 x)⟩
  have hleft (x : ℝ) (hx : x ≤ a) : γ x = 0 := by
    have hz : (∫ t in a..x, f t) = ∫ _t in a..x, (0:ℝ) := by
      apply intervalIntegral.integral_congr
      rw [Set.uIcc_of_ge hx]
      intro t ht
      have hn : (t-a)/d ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht.2) hd.le
      simp [f, max_eq_left ((min_le_left _ ((b-t)/d)).trans hn)]
    simp [γ, hz]
  have hright (x : ℝ) (hx : b ≤ x) : γ x = r := by
    have hz : (∫ t in b..x, f t) = ∫ _t in b..x, (0:ℝ) := by
      apply intervalIntegral.integral_congr
      rw [Set.uIcc_of_le hx]
      intro t ht
      have hn : (b-t)/d ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht.1) hd.le
      simp [f, max_eq_left ((min_le_right ((t-a)/d) _).trans hn)]
    unfold γ
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (cf.intervalIntegrable a b) (cf.intervalIntegrable b x), hz, intervalIntegral.integral_zero,
      add_zero]
    exact div_mul_cancel₀ _ hpos.ne'
  have hm := monotone_of_deriv_nonneg hγ (fun x => (hb x).1)
  refine ⟨γ, hc, ?_, hb, hleft, hright⟩
  intro x
  by_cases ha : x ≤ a
  · rw [hleft x ha]
    exact ⟨le_rfl, sub_nonneg.mpr hab.le⟩
  have hlow := hm (le_of_not_ge ha)
  rw [hleft a le_rfl] at hlow
  refine ⟨hlow, ?_⟩
  rcases le_total b x with hx|hx
  · rw [hright x hx]
    exact hrb.le
  exact (hm hx).trans ((hright b le_rfl).le.trans hrb.le)

#print axioms exists_ramp
end Helson
