import FluxComparison

noncomputable section
namespace Helson
open MeasureTheory Filter Topology Set
open scoped Real

/-- Lower bound on the hyperbolic perimeter defined by testing divergence. -/
def DiskFluxBound : Prop :=
  ∀ K : Set ℂ, IsCompact K → K ⊆ Metric.ball (0:ℂ) 1 →
    let A := ∫ z, K.indicator tauWeight z ∂diskArea
    ∀ c < Real.sqrt (4*π)*Real.sqrt (A*(1+A)),
      ∃ X Y : ℂ → ℝ, ContDiff ℝ 1 X ∧ ContDiff ℝ 1 Y ∧
        (∀ z : ℂ, ‖z‖ < 1 → X z ^ 2 + Y z ^ 2 ≤ tauWeight z) ∧
        c < ∫ z, K.indicator (planeDiv X Y) z ∂diskArea

theorem isoperimetry_of_flux (geom : DiskFluxBound) : DiskIsoperimetry := by
  intro K hk hs f hf ht A c hc
  obtain ⟨X,Y,cx,cy,hw,hc'⟩ := geom K hk hs c hc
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

#print axioms isoperimetry_of_flux
end Helson
