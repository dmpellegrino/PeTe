import ConnectedLevels

noncomputable section
namespace Helson
open MeasureTheory Filter Topology Set
open scoped Real

/-- A divergence test is needed only at the set being approximated. -/
theorem perimeter_at {K : Set ℂ} (geom : FluxAt K) :
    ∀ f : ℝ → ℂ → ℝ,
    (∀ᶠ h in 𝓝[>] (0:ℝ), ContDiff ℝ 1 (f h) ∧
      tsupport (f h) ⊆ Metric.ball (0:ℂ) 1 ∧ ∀ z, f h z ∈ Icc (0:ℝ) 1) →
    (∀ z, Tendsto (fun h => f h z) (𝓝[>] (0:ℝ)) (𝓝 (K.indicator (fun _ => (1:ℝ)) z))) →
    let A := ∫ z, K.indicator tauWeight z ∂diskArea
    ∀ c < Real.sqrt (4*π)*Real.sqrt (A*(1+A)), ∀ᶠ h in 𝓝[>] (0:ℝ),
      c ≤ ∫ z, Real.sqrt (planeEnergy (f h) z) * Real.sqrt (tauWeight z) ∂diskArea := by
  intro f hf ht A c hc
  obtain ⟨X,Y,cx,cy,hw,hc'⟩ := geom c hc
  let D := planeDiv X Y
  have hi : Integrable D diskArea := div_integrable cx cy
  have hm : ∀ᶠ h in 𝓝[>] (0:ℝ), AEStronglyMeasurable (fun z => f h z * D z) diskArea :=
    hf.mono fun _ H => H.1.continuous.aestronglyMeasurable.mul hi.aestronglyMeasurable
  have hb : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ᵐ z ∂diskArea, ‖f h z * D z‖ ≤ ‖D z‖ := by
    filter_upwards [hf] with h H
    filter_upwards with z
    rw [norm_mul, Real.norm_of_nonneg (H.2.2 z).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (H.2.2 z).2
  have hl : ∀ᵐ z ∂diskArea, Tendsto (fun h => f h z * D z) (𝓝[>] (0:ℝ))
      (𝓝 (K.indicator D z)) := by
    filter_upwards with z
    have he : K.indicator D z = K.indicator (fun _ => (1:ℝ)) z * D z := by
      by_cases hz : z ∈ K <;> simp [hz]
    rw [he]
    exact (ht z).mul_const _
  have lim := tendsto_integral_filter_of_dominated_convergence
    (F := fun h z => f h z * D z) (fun z => ‖D z‖) hm hb hi.norm hl
  filter_upwards [hf, lim.eventually (lt_mem_nhds hc')] with h H he
  exact (le_of_lt he).trans (flux_comparison H.1 H.2.1 cx cy hw)

theorem perimeter_of_connected (geom : ConnectedFlux) : LevelPerimeter := by
  intro g cg hs _
  filter_upwards [(variation_mono cg hs).ae_differentiableAt, connected_levels geom cg.continuous hs] with t ht hg
  intro ht0
  let K := {z : ℂ | t ≤ g z}
  obtain ⟨γ,hγ⟩ := ramp_family ht0
  let f := fun (h : ℝ) (z : ℂ) => γ h (g z) / (h/(1+h))
  have hf : ∀ᶠ h in 𝓝[>] (0:ℝ), ContDiff ℝ 1 (f h) ∧
      tsupport (f h) ⊆ Metric.ball (0:ℂ) 1 ∧ ∀ z, f h z ∈ Icc (0:ℝ) 1 := by
    filter_upwards [hγ, Ioo_mem_nhdsGT ht0] with h H hh
    have hh0 := hh.1
    exact ramp_compact cg hs H.1 (H.2.2.2.1 0 (sub_nonneg.mpr hh.2.le)) (by positivity) H.2.1
  have lim (z : ℂ) : Tendsto (fun h => f h z) (𝓝[>] (0:ℝ))
      (𝓝 (K.indicator (fun _ => (1:ℝ)) z)) := by
    apply tendsto_const_nhds.congr'
    by_cases hz : t ≤ g z
    · rw [indicator_of_mem (show z ∈ K from hz)]
      filter_upwards [hγ, Ioo_mem_nhdsGT ht0] with h H hh
      have hh0 := hh.1
      simp only [f, H.2.2.2.2 _ hz, div_self (show h/(1+h) ≠ 0 by positivity)]
    · rw [indicator_of_not_mem (show z ∉ K from hz)]
      filter_upwards [hγ, Ioo_mem_nhdsGT (sub_pos.mpr (lt_of_not_ge hz))] with h H hh
      have hw : g z ≤ t-h := by linarith only [hh.2]
      simp only [f, H.2.2.2.1 _ hw, zero_div]
  have ha : (∫ z, K.indicator tauWeight z ∂diskArea) = closedTail g t := by
    simp only [K, indicator, mem_setOf_eq, closedTail]
  have hi := perimeter_at (hg ht0) f hf lim
  dsimp only at hi
  rw [ha] at hi
  apply le_of_forall_lt_imp_le_of_dense
  intro c hc
  apply ge_of_tendsto (ramp_slope_limit ht)
  filter_upwards [hi c hc, hγ, hf, Ioo_mem_nhdsGT ht0] with h hlow H hh hh'
  have hh0 := hh'.1
  have hr : 0 < h/(1+h) := by positivity
  exact hlow.trans (variation_band cg hs hh.1 hh.2.1 (sub_lt_self t hh0) hr
    (ramp_energy cg H.1 H.2.2.1 H.2.2.2.1 H.2.2.2.2 hr))


theorem sobolev_of_connected (geom : ConnectedFlux) : DiskSobolev :=
  sobolev_of_level_perimeter (perimeter_of_connected geom)

variable {n : ℕ} {p κ : ℝ}

theorem rotation_of_connected (geom : ConnectedFlux) (hp : 1 < p) (hpk : p ≤ κ) (hu : κ ≤ 2)
    (P : MvPolynomial (Fin n) ℂ)
    (hn : ∫ y, polynomialDensity κ P y ∂bergmanLaw n p = 1) :
    let g := polynomialMarginal p κ P
    let L := marginalLoss p g
    let K := stabilityConstant 1632
    ∃ (w : Fin n → ℂ) (R : ℝ), (∀ j, ‖w j‖ < 1) ∧ centeredAt p g w ∧
      1 ≤ R ∧ scale (radii w) (diskK w) (1/R) = (Real.log R)^4 ∧
      (∑ j, ∫ z in escapeSet p (g j) (w j) 4, g j z ∂bergman p) ≤ (4*K)*L ∧
      Real.sqrt (cutoff R) * commonOverlap p (tensorDensity g) ≤ 80 * Real.exp (2*K*L) ∧
      (∫ s in (1/cutoff R)..1, ‖poissonPair p κ P s‖/s) ≤
        5*(4*(L+2*K*L+1)/((1/80)*(1/(20*π))))^(1/4 : ℝ) := by
  exact rotation_of_sobolev (sobolev_of_connected geom) hp hpk hu P hn

#print axioms perimeter_at
#print axioms perimeter_of_connected
#print axioms sobolev_of_connected
#print axioms rotation_of_connected
end Helson
