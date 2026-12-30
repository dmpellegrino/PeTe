import FluxCutoff
noncomputable section
namespace Helson
open Set Filter Topology MeasureTheory
open scoped Real

variable {K H : Set ℂ} {X Y θ : ℂ → ℝ}

theorem hypMass_int (hk : IsCompact K) (hs : K ⊆ Metric.ball (0:ℂ) 1) :
    Integrable (K.indicator tauWeight) diskArea := by
  have c : ContinuousOn tauWeight K := by
    unfold tauWeight
    apply ContinuousOn.div continuousOn_const (by fun_prop)
    intro z hz
    have h := hs hz
    rw [Metric.mem_ball, dist_zero_right] at h
    exact pow_ne_zero _ (diskBase_pos h).ne'
  exact ((c.integrableOn_compact hk).mono_measure Measure.restrict_le_self).integrable_indicator
    hk.measurableSet

theorem hypMass_pos (K : Set ℂ) : 0 ≤ hypMass K := by
  apply integral_nonneg
  intro z
  exact indicator_nonneg (fun z _ => by unfold tauWeight; positivity) z

theorem isoTarget_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : isoTarget a ≤ isoTarget b :=
  mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
    (mul_le_mul hab (by linarith) (by linarith) (ha.trans hab))) (Real.sqrt_nonneg _)

theorem div_local {X' Y' : ℂ → ℝ} {z : ℂ}
    (hx : X =ᶠ[𝓝 z] X') (hy : Y =ᶠ[𝓝 z] Y') :
    planeDiv X Y z = planeDiv X' Y' z := by
  rw [planeDiv, planeDiv, hx.fderiv_eq, hy.fderiv_eq]

theorem remove_direction (cx : ContDiff ℝ 1 X) (ct : ContDiff ℝ 1 θ)
    (hs : H ⊆ Metric.ball (0:ℂ) 1) (ht : tsupport θ ⊆ H)
    (kh : K ⊆ H) (he : ∀ z ∈ H \ K, θ =ᶠ[𝓝 z] (fun _ => 1)) (d : ℂ) (mH : MeasurableSet H) :
    (∫ z, K.indicator (fun w => fderiv ℝ (fun y => (1-θ y)*X y) w d) z ∂diskArea) =
    (∫ z, H.indicator (fun w => fderiv ℝ X w d) z ∂diskArea) := by
  have ci : Integrable (fun z => fderiv ℝ X z d) diskArea :=
    ((cx.continuous_fderiv le_rfl).clm_apply continuous_const).continuousOn.integrableOn_compact
      (isCompact_closedBall _ _)
  obtain ⟨ip,ep⟩ := product_flux ct (ht.trans hs) cx d
  rw [← sub_zero (∫ z, H.indicator (fun w => fderiv ℝ X w d) z ∂diskArea), ← ep,
    ← integral_sub (ci.indicator mH) ip]
  apply integral_congr_ae
  filter_upwards with z
  by_cases hz : z ∈ H
  · rw [indicator_of_mem hz]
    by_cases h : z ∈ K
    · rw [indicator_of_mem h]
      have ee : (fun y => (1-θ y)*X y) = fun y => X y - θ y * X y := by
        funext y; ring
      simp only [ee, fderiv_sub (cx.differentiable le_rfl z)
        ((ct.mul cx).differentiable le_rfl z), ContinuousLinearMap.sub_apply]
    · have ee : (fun y => θ y * X y) =ᶠ[𝓝 z] X := by
        filter_upwards [he z ⟨hz,h⟩] with y hy
        simp [hy]
      rw [indicator_of_not_mem h, ee.fderiv_eq, sub_self]
  · have ee : (fun y => θ y * X y) =ᶠ[𝓝 z] (fun _ => 0) := by
      filter_upwards [not_mem_tsupport_iff_eventuallyEq.mp (fun h => hz (ht h))] with y hy
      simp [hy]
    rw [indicator_of_not_mem (fun h => hz (kh h)), indicator_of_not_mem hz, ee.fderiv_eq]
    simp

#print axioms hypMass_int
#print axioms hypMass_pos
#print axioms isoTarget_mono
#print axioms div_local
#print axioms remove_direction
end Helson
