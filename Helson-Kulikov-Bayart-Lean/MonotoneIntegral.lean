import QuotientIntegral

noncomputable section
namespace Helson
open MeasureTheory Filter Set
open scoped Topology

/-- A monotone function need not be absolutely continuous. -/
theorem monotone_increment {x y : ℝ} (hxy : x < y) {F g : ℝ → ℝ}
    (hm : MonotoneOn F (Icc x y)) (ig : IntegrableOn g (Ioc x y))
    (hg : ∀ t ∈ Ioc x y, 0 ≤ g t)
    (hd : ∀ᵐ t ∂volume.restrict (Ioo x y), ∃ d : ℝ, HasDerivAt F d t ∧ g t ≤ d) :
    (∫ t in Ioc x y, g t) ≤ F y - F x := by
  let μ := (volume : Measure ℝ).restrict (Ioc x y)
  let Q := fun (h t : ℝ) => (F (min (t+h) y) - F t)/h
  let B := fun (h t : ℝ) => min (Q h t) (g t)
  have hh : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h ∧ h ≤ y-x := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (sub_pos.mpr hxy))] with h h0 hu
    exact ⟨h0, le_of_lt hu⟩
  have hi : ∀ᶠ h : ℝ in 𝓝[>] 0, Integrable (Q h) μ ∧
      (∫ t, Q h t ∂μ) ≤ F y - F x := by
    filter_upwards [hh] with h h0
    exact quotient_integral hxy h0.1 h0.2 F hm
  have hj : ∀ᶠ h : ℝ in 𝓝[>] 0, Integrable (B h) μ := by
    filter_upwards [hi] with h he
    exact he.1.inf ig

  have hb : ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ᵐ t ∂μ, ‖B h t‖ ≤ g t := by
    filter_upwards [hh] with h h0
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have ht' : t ≤ min (t+h) y := le_min (le_add_of_nonneg_right h0.1.le) ht.2
    have hq : 0 ≤ Q h t := div_nonneg (sub_nonneg.mpr (hm ⟨ht.1.le,ht.2⟩
      ⟨ht.1.le.trans ht',min_le_right _ _⟩ ht')) h0.1.le
    rw [Real.norm_eq_abs, abs_of_nonneg (le_min hq (hg t ht))]
    exact min_le_right _ _
  have ht : ∀ᵐ t ∂μ, Tendsto (fun h => B h t) (𝓝[>] 0) (𝓝 (g t)) := by
    unfold μ
    rw [← restrict_Ioo_eq_restrict_Ioc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo,hd] with t ht he
    obtain ⟨d,hd',hle⟩ := he
    have ht' : Tendsto (fun h => Q h t) (𝓝[>] 0) (𝓝 d) := by
      apply hd'.tendsto_slope_zero_right.congr'
      filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (sub_pos.mpr ht.2))] with h hu
      have hle' : t+h ≤ y := by
        have h' : h < y-t := hu
        linarith
      simp only [Q, min_eq_left hle', smul_eq_mul, div_eq_mul_inv, mul_comm]
    simpa only [min_eq_right hle] using ht'.min (tendsto_const_nhds (x := g t))
  have hlim := tendsto_integral_filter_of_dominated_convergence (μ := μ) (F := B)
    (f := g) g (hj.mono fun _ h => h.aestronglyMeasurable) hb ig ht
  apply le_of_tendsto hlim
  filter_upwards [hi,hj] with h h1 h2
  exact (integral_mono h2 h1.1 (fun t => min_le_left _ _)).trans h1.2

#print axioms monotone_increment
end Helson
