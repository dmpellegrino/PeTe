import FluxLimit
noncomputable section
namespace Helson
open MeasureTheory Set Filter Topology
open scoped Real

def Beats (K : Set ℂ) (c : ℝ) : Prop :=
  ∃ X Y : ℂ → ℝ, ContDiff ℝ 1 X ∧ ContDiff ℝ 1 Y ∧
    (∀ z : ℂ, ‖z‖ < 1 → X z ^ 2 + Y z ^ 2 ≤ tauWeight z) ∧
    c < ∫ z, K.indicator (planeDiv X Y) z ∂diskArea

theorem beats_enlarge {F K : Set ℂ} (hf : IsCompact F) (sub : F ⊆ K)
    (hc : IsClosed (K \ F)) {c : ℝ} (good : Beats F c) : Beats K c := by
  obtain ⟨X,Y,cx,cy,hw,hx⟩ := good
  obtain ⟨θ,cd,hb,he,hs⟩ := flux_cutoff hf hc.isOpen_compl
    (show F ⊆ (K \ F)ᶜ from fun _ hz hy => hy.2 hz)
  refine ⟨_,_,cd.mul cx,cd.mul cy,?_,?_⟩
  · intro z hz
    have h1 : θ z ^ 2 ≤ 1 := by nlinarith [(hb z).1,(hb z).2]
    rw [mul_pow,mul_pow,← mul_add]
    exact (mul_le_of_le_one_left (by positivity) h1).trans (hw z hz)
  · apply hx.trans_eq
    apply integral_congr_ae
    filter_upwards with z
    by_cases hz : z ∈ F
    · have e (f : ℂ → ℝ) : (fun w => θ w * f w) =ᶠ[𝓝 z] f := by
        filter_upwards [he z hz] with w hw
        simp [hw]
      simp [hz,sub hz,div_local (e X) (e Y)]
    by_cases hk : z ∈ K
    · have e (f : ℂ → ℝ) : (fun w => θ w * f w) =ᶠ[𝓝 z] (fun _ => 0) := by
        filter_upwards [not_mem_tsupport_iff_eventuallyEq.mp
          (show z ∉ tsupport θ from fun h => hs h ⟨hk,hz⟩)] with w hw
        simp [hw]
      rw [indicator_of_not_mem hz, indicator_of_mem hk, div_local (e X) (e Y)]
      simp [planeDiv]
    simp [hz,hk]

#print axioms beats_enlarge
end Helson
