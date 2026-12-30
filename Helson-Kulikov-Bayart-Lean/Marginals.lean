import Means

noncomputable section
namespace Helson
open MeasureTheory

def HasMarginals {n : ℕ} (p : ℝ) (q : (Fin n → ℂ) → ℝ) (g : Fin n → ℂ → ℝ) :=
  ∀ j, Measure.map (fun y => y j) ((bergmanLaw n p).withDensity fun y => ENNReal.ofReal (q y)) =
    (bergman p).withDensity fun z => ENNReal.ofReal (g j z)

variable {n : ℕ} {p : ℝ} {q : (Fin n → ℂ) → ℝ} {g : Fin n → ℂ → ℝ}

theorem marginal_ac (hm : HasMarginals p q g) (mg : ∀ j, Measurable (g j)) (mq : Measurable q) :
    ∀ᵐ y ∂bergmanLaw n p, 0 < q y → ∀ j, 0 < g j (y j) := by
  have ha : ∀ᵐ y ∂(bergmanLaw n p).withDensity (fun y => ENNReal.ofReal (q y)),
      ∀ j, 0 < g j (y j) := by
    rw [ae_all_iff]
    intro j
    have ht : ∀ᵐ z ∂(bergman p).withDensity (fun z => ENNReal.ofReal (g j z)), 0 < g j z := by
      rw [ae_withDensity_iff (mg j).ennreal_ofReal]
      exact Filter.Eventually.of_forall fun _ => ENNReal.ofReal_ne_zero_iff.mp
    rw [← hm j] at ht
    exact ae_of_ae_map (measurable_pi_apply j).aemeasurable ht
  rw [ae_withDensity_iff mq.ennreal_ofReal] at ha
  filter_upwards [ha] with y hy
  exact fun h => hy (ENNReal.ofReal_ne_zero_iff.mpr h)

theorem marginal_mass (hm : HasMarginals p q g) (mq : Measurable q) (hq : ∀ y, 0 ≤ q y)
    (nq : ∫ y, q y ∂bergmanLaw n p = 1) (mg : ∀ j, Measurable (g j))
    (hg : ∀ j z, 0 ≤ g j z) (j : Fin n) : ∫ z, g j z ∂bergman p = 1 := by
  have he := congrArg (fun μ : Measure ℂ => μ Set.univ) (hm j)
  dsimp only at he
  rw [Measure.map_apply (measurable_pi_apply j) MeasurableSet.univ, Set.preimage_univ,
    withDensity_apply _ MeasurableSet.univ, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, Measure.restrict_univ] at he
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hq)
    mq.aestronglyMeasurable, he] at nq
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall (hg j))
    (mg j).aestronglyMeasurable]
  exact nq

#print axioms marginal_ac
#print axioms marginal_mass
end Helson
