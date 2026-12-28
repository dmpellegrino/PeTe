module
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public section
open MeasureTheory
namespace APSS

/-- Exchanging the two independent copies in any subset of rows preserves
the law of the whole family of independent pairs. -/
theorem row_swap_preserving {ι : Type*} [Fintype ι] {E : ι → Type*}
    [∀ i, MeasurableSpace (E i)] (μ : ∀ i, Measure (E i))
    [∀ i, IsProbabilityMeasure (μ i)] (σ : ι → Bool) :
    MeasurePreserving
      (fun z : (∀ i, E i × E i) => fun i => if σ i then (z i).swap else z i)
      (Measure.pi fun i => (μ i).prod (μ i)) (Measure.pi fun i => (μ i).prod (μ i)) := by
  refine measurePreserving_pi (fun i => (μ i).prod (μ i)) (fun i => (μ i).prod (μ i))
    (f := fun i z => if σ i then z.swap else z) ?_
  intro i
  cases h : σ i
  · have H := MeasurePreserving.id ((μ i).prod (μ i))
    change MeasurePreserving (fun z => z) _ _ at H
    simpa [h] using H
  · simpa [h] using (Measure.measurePreserving_swap (μ := μ i) (ν := μ i))

/-- Sign changes of differences of row values preserve their joint law.
Here E may be the space of complete row vectors and F a scalar test. -/
theorem row_difference_sign_law {ι : Type*} [Fintype ι] {E : ι → Type*}
    [∀ i, MeasurableSpace (E i)] (μ : ∀ i, Measure (E i))
    [∀ i, IsProbabilityMeasure (μ i)] (σ : ι → Bool)
    (F : (i : ι) → E i → ℝ) (hF : ∀ i, Measurable (F i)) :
    (Measure.pi fun i => (μ i).prod (μ i)).map
      (fun z : (∀ i, E i × E i) => fun i =>
        if σ i then -(F i (z i).1-F i (z i).2) else F i (z i).1-F i (z i).2) =
    (Measure.pi fun i => (μ i).prod (μ i)).map
      (fun z : (∀ i, E i × E i) => fun i => F i (z i).1-F i (z i).2) := by
  let D : (∀ i, E i × E i) → (ι → ℝ) :=
    fun z i => F i (z i).1-F i (z i).2
  let S : (∀ i, E i × E i) → (∀ i, E i × E i) :=
    fun z i => if σ i then (z i).swap else z i
  have hS := row_swap_preserving μ σ
  have hD : Measurable D := by
    apply measurable_pi_iff.mpr
    intro i
    exact ((hF i).comp (measurable_fst.comp (measurable_pi_apply i))).sub
      ((hF i).comp (measurable_snd.comp (measurable_pi_apply i)))
  have he : (fun z : (∀ i, E i × E i) => fun i =>
    if σ i then -(F i (z i).1-F i (z i).2) else F i (z i).1-F i (z i).2) = D ∘ S := by
    funext z i
    cases h : σ i <;> simp [D,S,h,neg_sub]
  rw [he, ← Measure.map_map hD hS.measurable, hS.map_eq]

/-- The joint difference law remains unchanged for all measurable scalar
tests, including powers of suprema once their measurability is shown. -/
theorem row_difference_test_integral {ι : Type*} [Fintype ι] {E : ι → Type*}
    [∀ i, MeasurableSpace (E i)] (μ : ∀ i, Measure (E i))
    [∀ i, IsProbabilityMeasure (μ i)] (σ : ι → Bool)
    (F : (i : ι) → E i → ℝ) (hF : ∀ i, Measurable (F i))
    (G : (ι → ℝ) → ℝ) (hG : Measurable G) :
    (∫ z, G (fun i => if σ i then -(F i (z i).1-F i (z i).2)
      else F i (z i).1-F i (z i).2) ∂(Measure.pi fun i => (μ i).prod (μ i))) =
    (∫ z, G (fun i => F i (z i).1-F i (z i).2) ∂(Measure.pi fun i => (μ i).prod (μ i))) := by
  let D : (∀ i, E i × E i) → (ι → ℝ) :=
    fun z i => F i (z i).1-F i (z i).2
  let S : (∀ i, E i × E i) → (∀ i, E i × E i) :=
    fun z i => if σ i then (z i).swap else z i
  have hS := row_swap_preserving μ σ
  have hD : Measurable D := by
    apply measurable_pi_iff.mpr
    intro i
    exact ((hF i).comp (measurable_fst.comp (measurable_pi_apply i))).sub
      ((hF i).comp (measurable_snd.comp (measurable_pi_apply i)))
  have he (z : (∀ i, E i × E i)) : (fun i =>
      if σ i then -(F i (z i).1-F i (z i).2) else F i (z i).1-F i (z i).2) = D (S z) := by
    funext i
    cases h : σ i <;> simp [D,S,h,neg_sub]
  simp_rw [he]
  have H := integral_map (μ := Measure.pi fun i => (μ i).prod (μ i))
    hS.measurable.aemeasurable (hG.comp hD).aestronglyMeasurable
  rw [hS.map_eq] at H
  exact H.symm

#print axioms row_swap_preserving
#print axioms row_difference_sign_law
#print axioms row_difference_test_integral
end APSS
