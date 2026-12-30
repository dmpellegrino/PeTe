import FluxLocal
noncomputable section
namespace Helson
open MeasureTheory Set Filter Topology
open scoped Real
variable {K H : Set ℂ} {X Y : ℂ → ℝ}

theorem split_flux (mk : MeasurableSet K) (cx : ContDiff ℝ 1 X) (cy : ContDiff ℝ 1 Y) :
    (∫ z, K.indicator (planeDiv X Y) z ∂diskArea) =
      (∫ z, K.indicator (fun w => fderiv ℝ X w 1) z ∂diskArea) +
      (∫ z, K.indicator (fun w => fderiv ℝ Y w Complex.I) z ∂diskArea) := by
  have hi {Z : ℂ → ℝ} (cz : ContDiff ℝ 1 Z) (d : ℂ) :
      Integrable (K.indicator (fun w => fderiv ℝ Z w d)) diskArea := by
    apply Integrable.indicator _ mk
    exact ((cz.continuous_fderiv le_rfl).clm_apply continuous_const).continuousOn.integrableOn_compact
      (isCompact_closedBall _ _)
  rw [← integral_add (hi cx 1) (hi cy Complex.I)]
  apply integral_congr_ae
  filter_upwards with z
  by_cases h : z ∈ K <;> simp [h,planeDiv]

theorem flux_remove_holes (hH : IsCompact H) (hs : H ⊆ Metric.ball (0:ℂ) 1)
    (hk : IsCompact K) (kh : K ⊆ H) (hi : closure (H \ K) ⊆ interior H)
    (good : FluxAt H) : FluxAt K := by
  have hc := hH.of_isClosed_subset isClosed_closure (hi.trans interior_subset)
  obtain ⟨θ,ct,bt,et,st⟩ := flux_cutoff hc isOpen_interior hi
  have hm : hypMass K ≤ hypMass H := by
    apply integral_mono (hypMass_int hk (kh.trans hs)) (hypMass_int hH hs)
    intro z
    by_cases hz : z ∈ K
    · simp [hz, kh hz]
    · rw [indicator_of_not_mem hz]
      exact indicator_nonneg (fun z _ => by unfold tauWeight; positivity) _
  intro c he
  obtain ⟨X,Y,cx,cy,hw,hc'⟩ := good c (he.trans_le (isoTarget_mono (hypMass_pos K) hm))
  have cd : ContDiff ℝ 1 (fun y => 1-θ y) := contDiff_const.sub ct
  have ht : ∀ z ∈ H \ K, θ =ᶠ[𝓝 z] (fun _ => 1) := fun z hz => et z (subset_closure hz)
  refine ⟨_,_,cd.mul cx,cd.mul cy,?_,?_⟩
  · intro z hz
    have h : (1-θ z)^2 ≤ 1 := by nlinarith [(bt z).1,(bt z).2]
    rw [mul_pow,mul_pow,← mul_add]
    exact (mul_le_of_le_one_left (by positivity) h).trans (hw z hz)
  · rw [split_flux hk.measurableSet (cd.mul cx) (cd.mul cy),
      remove_direction cx ct hs (st.trans interior_subset) kh ht _ hH.measurableSet,
      remove_direction cy ct hs (st.trans interior_subset) kh ht _ hH.measurableSet,
      ← split_flux hH.measurableSet cx cy]
    exact hc'

#print axioms split_flux
#print axioms flux_remove_holes
end Helson
