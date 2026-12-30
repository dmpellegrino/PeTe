import CubicCut

noncomputable section
namespace Helson
open MeasureTheory Set

def layerTail (u : ℂ → ℝ) (x : ℝ) : ℝ :=
  ∫ z, (if x < u z then tauWeight z else 0) ∂diskArea

def layers (u : ℂ → ℝ) (z : ℂ) (x : ℝ) : ℝ :=
  if x < u z then tauWeight z else 0

theorem layer_interval {u : ℂ → ℝ} {z : ℂ} (hu : u z ∈ Icc (0:ℝ) 1) :
    (∫ x in Ioc (0:ℝ) 1, layers u z x) = u z * tauWeight z := by
  have hs : Ioc (0:ℝ) 1 ∩ Iio (u z) = Ioo 0 (u z) := by
    ext x
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.le.trans hu.2⟩, h.2⟩⟩
  have he : layers u z = (Iio (u z)).indicator (fun _ => tauWeight z) := by
    funext x
    simp only [indicator, mem_Iio, layers]
  rw [he, setIntegral_indicator measurableSet_Iio, hs, setIntegral_const,
    Real.volume_real_Ioo_of_le hu.1, sub_zero, smul_eq_mul]

theorem layers_integrable {u : ℂ → ℝ} (mu : Measurable u)
    (hu : ∀ᵐ z ∂diskArea, u z ∈ Icc (0:ℝ) 1)
    (iu : Integrable (fun z => u z * tauWeight z) diskArea) :
    Integrable (Function.uncurry (layers u)) (diskArea.prod (volume.restrict (Ioc (0:ℝ) 1))) := by
  have hm : Measurable (Function.uncurry (layers u)) := by
    unfold Function.uncurry layers
    exact Measurable.ite (measurableSet_lt measurable_snd (mu.comp measurable_fst))
      (by unfold tauWeight; fun_prop) measurable_const
  apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
  constructor
  · filter_upwards with z
    have he : layers u z = (Iio (u z)).indicator (fun _ => tauWeight z) := by
      funext x
      simp only [indicator, mem_Iio, layers]
    change Integrable (layers u z) _
    rw [he]
    exact (integrable_const (tauWeight z)).indicator measurableSet_Iio
  · apply iu.congr
    filter_upwards [hu] with z hz
    refine (layer_interval hz).symm.trans ?_
    apply integral_congr_ae
    filter_upwards with x
    change layers u z x = ‖layers u z x‖
    rw [Real.norm_eq_abs, abs_of_nonneg]
    unfold layers tauWeight
    split <;> positivity

theorem layer_mass {u : ℂ → ℝ} (mu : Measurable u)
    (hu : ∀ᵐ z ∂diskArea, u z ∈ Icc (0:ℝ) 1)
    (iu : Integrable (fun z => u z * tauWeight z) diskArea) :
    IntegrableOn (layerTail u) (Ioc 0 1) volume ∧
    (∫ x in Ioc 0 1, layerTail u x) = ∫ z, u z * tauWeight z ∂diskArea := by
  letI : IsFiniteMeasure diskArea := isFiniteMeasure_restrict.mpr measure_closedBall_lt_top.ne
  have hi := layers_integrable mu hu iu
  refine ⟨hi.integral_prod_right, (integral_integral_swap hi).symm.trans ?_⟩
  apply integral_congr_ae
  filter_upwards [hu] with z hz
  exact layer_interval hz

#print axioms layer_interval
#print axioms layers_integrable
#print axioms layer_mass
end Helson
