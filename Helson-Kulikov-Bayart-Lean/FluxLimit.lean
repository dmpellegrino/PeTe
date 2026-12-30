import FluxPieces
noncomputable section
namespace Helson
open MeasureTheory Set Filter Topology
open scoped Real

theorem flux_exhaustion {K : Set ℂ} (F : ℕ → Set ℂ) (hf : ∀ i, IsCompact (F i))
    (sub : ∀ i, F i ⊆ K) (hc : ∀ i, IsClosed (K \ F i))
    (good : ∀ i, FluxAt (F i))
    (lim : Tendsto (fun i => hypMass (F i)) atTop (𝓝 (hypMass K))) : FluxAt K := by
  intro c h
  have ct : Continuous isoTarget := by unfold isoTarget; fun_prop
  obtain ⟨i,hi⟩ := ((ct.continuousAt.tendsto.comp lim).eventually (lt_mem_nhds h)).exists
  obtain ⟨X,Y,cx,cy,hw,hx⟩ := good i c hi
  obtain ⟨θ,cd,hb,he,hs⟩ := flux_cutoff (hf i) (hc i).isOpen_compl
    (show F i ⊆ (K \ F i)ᶜ from fun _ hz hy => hy.2 hz)
  refine ⟨_,_,cd.mul cx,cd.mul cy,?_,?_⟩
  · intro z hz
    have h1 : θ z ^ 2 ≤ 1 := by nlinarith [(hb z).1,(hb z).2]
    rw [mul_pow,mul_pow,← mul_add]
    exact (mul_le_of_le_one_left (by positivity) h1).trans (hw z hz)
  · apply hx.trans_eq
    apply integral_congr_ae
    filter_upwards with z
    by_cases hz : z ∈ F i
    · have e (f : ℂ → ℝ) : (fun w => θ w * f w) =ᶠ[𝓝 z] f := by
        filter_upwards [he z hz] with w hw
        simp [hw]
      simp [hz,sub i hz,div_local (e X) (e Y)]
    by_cases hk : z ∈ K
    · have e (f : ℂ → ℝ) : (fun w => θ w * f w) =ᶠ[𝓝 z] (fun _ => 0) := by
        filter_upwards [not_mem_tsupport_iff_eventuallyEq.mp
          (show z ∉ tsupport θ from fun h => hs h ⟨hk,hz⟩)] with w hw
        simp [hw]
      rw [indicator_of_not_mem hz, indicator_of_mem hk, div_local (e X) (e Y)]
      simp [planeDiv]
    simp [hz,hk]

theorem flux_ae_cover {K : Set ℂ} (hk : IsCompact K) (hs : K ⊆ Metric.ball (0:ℂ) 1)
    (F : ℕ → Set ℂ) (hf : ∀ i, IsCompact (F i))
    (sub : ∀ i, F i ⊆ K) (hc : ∀ i, IsClosed (K \ F i))
    (good : ∀ i, FluxAt (F i))
    (cover : ∀ᵐ z ∂diskArea, z ∈ K → ∀ᶠ i in atTop, z ∈ F i) : FluxAt K := by
  apply flux_exhaustion F hf sub hc good
  apply tendsto_integral_filter_of_dominated_convergence
    (F := fun i => (F i).indicator tauWeight) (K.indicator tauWeight) _ _ (hypMass_int hk hs)
  · filter_upwards [cover] with z hz
    apply tendsto_const_nhds.congr'
    by_cases h : z ∈ K
    · filter_upwards [hz h] with i hi
      simp [hi,h]
    · filter_upwards with i
      simp [h, show z ∉ F i from fun hi => h (sub i hi)]
  · exact Eventually.of_forall fun i => (hypMass_int (hf i) ((sub i).trans hs)).aestronglyMeasurable
  · filter_upwards with i
    filter_upwards with z
    by_cases h : z ∈ F i
    · simp [h, sub i h, Real.norm_of_nonneg (show 0 ≤ tauWeight z by unfold tauWeight; positivity)]
    rw [indicator_of_not_mem h, norm_zero]
    exact indicator_nonneg (fun z _ => by unfold tauWeight; positivity) _

#print axioms flux_exhaustion
#print axioms flux_ae_cover
end Helson
