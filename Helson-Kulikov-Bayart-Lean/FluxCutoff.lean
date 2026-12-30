import CompactCalibration
noncomputable section
namespace Helson
open Filter Set Topology MeasureTheory
open scoped Real

theorem flux_cutoff {K U : Set ℂ} (hk : IsCompact K) (hu : IsOpen U) (hs : K ⊆ U) :
    ∃ θ : ℂ → ℝ, ContDiff ℝ 1 θ ∧ (∀ z, θ z ∈ Icc (0:ℝ) 1) ∧
      (∀ z ∈ K, θ =ᶠ[𝓝 z] (fun _ => 1)) ∧ tsupport θ ⊆ U := by
  rcases K.eq_empty_or_nonempty with e|ne
  · exact ⟨fun _ => 0, contDiff_const, by simp, by simp [e], by simp [tsupport]⟩
  obtain ⟨f,hf,cf,hb⟩ := hu.exists_smooth_support_eq
  obtain ⟨x,hx,hm⟩ := hk.exists_isMinOn ne cf.continuous.continuousOn
  have hp : 0 < f x := lt_of_le_of_ne (hb (mem_range_self x)).1
    (Ne.symm (show f x ≠ 0 from (show x ∈ Function.support f by rw [hf]; exact hs hx)))
  obtain ⟨γ,cγ,hg,hd,hl,hh⟩ := exists_ramp (a := f x/4) (b := f x/2) (r := f x/8)
    (by linarith) (by positivity) (by linarith)
  let θ := fun z => γ (f z)/(f x/8)
  have hr : 0 < f x/8 := by positivity
  refine ⟨θ, (cγ.comp (cf.of_le (by simp))).div_const _, ?_, ?_, ?_⟩
  · intro z
    refine ⟨div_nonneg (hg _).1 hr.le,(div_le_one hr).mpr ?_⟩
    rcases le_total (f x/2) (f z) with he|he
    · exact (hh _ he).le
    exact ((monotone_of_deriv_nonneg (cγ.differentiable le_rfl) (fun y => (hd y).1)) he).trans
      (hh _ le_rfl).le
  · intro z hz
    have ht : f x/2 < f z := lt_of_lt_of_le (by linarith) (hm hz)
    filter_upwards [cf.continuous.continuousAt.eventually (lt_mem_nhds ht)] with w hw
    exact (show γ (f w)/(f x/8) = 1 by rw [hh _ (le_of_lt hw), div_self hr.ne'])
  · intro z hz
    have he : f x/4 ≤ f z := by
      by_contra! he
      apply (not_mem_tsupport_iff_eventuallyEq.mpr ?_) hz
      filter_upwards [cf.continuous.continuousAt.eventually (gt_mem_nhds he)] with w hw
      simp [θ,hl _ (le_of_lt hw)]
    rw [← hf]
    exact (show 0 < f z by linarith).ne'

def hypMass (K : Set ℂ) := ∫ z, K.indicator tauWeight z ∂diskArea
def isoTarget (a : ℝ) := Real.sqrt (4*π)*Real.sqrt (a*(1+a))
def FluxAt (K : Set ℂ) : Prop :=
  ∀ c < isoTarget (hypMass K), ∃ X Y : ℂ → ℝ, ContDiff ℝ 1 X ∧ ContDiff ℝ 1 Y ∧
    (∀ z : ℂ, ‖z‖ < 1 → X z ^ 2 + Y z ^ 2 ≤ tauWeight z) ∧
    c < ∫ z, K.indicator (planeDiv X Y) z ∂diskArea

#print axioms flux_cutoff
end Helson
