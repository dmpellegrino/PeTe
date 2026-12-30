import LayerMass

noncomputable section
namespace Helson
open MeasureTheory

def closedTail (u : ℂ → ℝ) (x : ℝ) : ℝ :=
  ∫ z, (if x ≤ u z then tauWeight z else 0) ∂diskArea

theorem positive_level_integrable {u : ℂ → ℝ}
    (iu : Integrable (fun z => u z * tauWeight z) diskArea)
    {x : ℝ} (hx : 0 < x) {P : ℂ → Prop} [DecidablePred P]
    (mp : MeasurableSet {z | P z}) (hp : ∀ z, P z → x ≤ u z) :
    Integrable (fun z => if P z then tauWeight z else 0) diskArea := by
  have mt : Measurable tauWeight := by unfold tauWeight; fun_prop
  apply (iu.abs.div_const x).mono' (Measurable.ite mp mt measurable_const).aestronglyMeasurable
  filter_upwards with z
  change ‖if P z then tauWeight z else (0:ℝ)‖ ≤ |u z * tauWeight z| / x
  by_cases h : P z
  · have hw : 0 ≤ tauWeight z := by unfold tauWeight; positivity
    rw [if_pos h, Real.norm_eq_abs, abs_of_nonneg hw, le_div_iff₀ hx, mul_comm]
    exact (mul_le_mul_of_nonneg_right (hp z h) hw).trans (le_abs_self _)
  rw [if_neg h, norm_zero]
  positivity

theorem layer_sandwich {u v : ℂ → ℝ} (mu : Measurable u) (mv : Measurable v)
    (iu : Integrable (fun z => u z * tauWeight z) diskArea)
    (iv : Integrable (fun z => v z * tauWeight z) diskArea)
    {x y a : ℝ} (hx : 0 < x) (hy : 0 < y) (ha : 0 < a)
    (h : ∀ z : ℂ, ‖z‖ < 1 → u z ≤ v z ∧ v z ≤ u z + a) :
    layerTail u y ≤ closedTail v y ∧ closedTail v (x+2*a) ≤ layerTail u x := by
  have hi {t : ℝ} (ht : 0 < t) :
      Integrable (fun z => if t < u z then tauWeight z else 0) diskArea :=
    positive_level_integrable iu ht (measurableSet_lt measurable_const mu) (fun _ hz => hz.le)
  have hj {t : ℝ} (ht : 0 < t) :
      Integrable (fun z => if t ≤ v z then tauWeight z else 0) diskArea :=
    positive_level_integrable iv ht (measurableSet_le measurable_const mv) (fun _ hz => hz)
  have hd : ∀ᵐ z ∂diskArea, u z ≤ v z ∧ v z ≤ u z + a := by
    rw [diskArea_open]
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with z hz
    exact h z (by rwa [Metric.mem_ball, dist_zero_right] at hz)
  have hw (z : ℂ) : 0 ≤ tauWeight z := by unfold tauWeight; positivity
  constructor
  · apply integral_mono_ae (hi hy) (hj hy)
    filter_upwards [hd] with z hz
    by_cases hyz : y < u z
    · simp only [if_pos hyz, if_pos (hyz.le.trans hz.1), le_refl]
    simp only [if_neg hyz]
    split
    · exact hw z
    · exact le_rfl
  apply integral_mono_ae (hj (show 0 < x+2*a by positivity)) (hi hx)
  filter_upwards [hd] with z hz
  by_cases hxz : x+2*a ≤ v z
  · have hzu : x < u z := by linarith [hz.2]
    simp only [if_pos hxz, if_pos hzu, le_refl]
  simp only [if_neg hxz]
  split
  · exact hw z
  · exact le_rfl

#print axioms positive_level_integrable
#print axioms layer_sandwich
end Helson
