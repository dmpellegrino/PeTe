import Marginals
import SwapCoord

noncomputable section
namespace Helson
open MeasureTheory

def coordDensity {n : ℕ} (p : ℝ) (q : (Fin n → ℂ) → ℝ) (j : Fin n) (z : ℂ) :=
  ∫ y, q (Function.update y j z) ∂bergmanLaw n p

/-- Interchange the selected coordinate with an independent point of the disk. -/
theorem coord_marginal {n : ℕ} {p : ℝ} (hp : 1 < p) (q : (Fin n → ℂ) → ℝ)
    (cq : Continuous q) (hq : ∀ y, 0 ≤ q y) (nq : ∫ y, q y ∂bergmanLaw n p = 1) :
    HasMarginals p q (coordDensity p q) := by
  letI := bergman_probability hp
  letI := bergman_law_probability n hp
  let μ := bergmanLaw n p
  let ν := bergman p
  have iq : Integrable q μ := by
    by_contra hh
    exact zero_ne_one ((integral_undef hh).symm.trans nq)
  intro j
  let T := fun x : (Fin n → ℂ) × ℂ => Function.update x.1 j x.2
  have hfst : MeasurePreserving Prod.fst (μ.prod ν) μ :=
    ⟨measurable_fst, by rw [Measure.map_fst_prod, measure_univ, one_smul]⟩
  have ht : MeasurePreserving T (μ.prod ν) μ := hfst.comp (swap_coord_preserving hp j)
  have it : Integrable (q ∘ T) (μ.prod ν) := (ht.integrable_comp iq.aestronglyMeasurable).mpr iq
  have ig : Integrable (coordDensity p q j) ν := it.integral_prod_right
  have hg (z : ℂ) : 0 ≤ coordDensity p q j z := integral_nonneg fun _ => hq _
  ext s hs
  let A := (fun y : Fin n → ℂ => y j) ⁻¹' s
  have ha : MeasurableSet A := (measurable_pi_apply j) hs
  have hs' : T ⁻¹' A = Set.univ ×ˢ s := by
    ext x
    simp [T, A]
  have he := setIntegral_map ha
    (cq.measurable.aestronglyMeasurable (μ := Measure.map T (μ.prod ν)))
    ht.measurable.aemeasurable
  rw [ht.map_eq, hs', ← Measure.prod_restrict, Measure.restrict_univ] at he
  have ir : Integrable (q ∘ T) (μ.prod (ν.restrict s)) := by
    rw [← Measure.restrict_univ (μ := μ), Measure.prod_restrict]
    exact it.integrableOn
  have hset : (∫ y in A, q y ∂μ) = ∫ z in s, coordDensity p q j z ∂ν :=
    he.trans (integral_prod_symm _ ir)
  rw [Measure.map_apply (measurable_pi_apply j) hs, withDensity_apply _ ha,
    withDensity_apply _ hs]
  rw [← ofReal_integral_eq_lintegral_ofReal (show IntegrableOn q A μ from iq.integrableOn)
        (Filter.Eventually.of_forall hq),
      ← ofReal_integral_eq_lintegral_ofReal
        (show IntegrableOn (coordDensity p q j) s ν from ig.integrableOn)
        (Filter.Eventually.of_forall hg), hset]

#print axioms coord_marginal
end Helson
