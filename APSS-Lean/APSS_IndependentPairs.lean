module
public import APSS_RowSymmetry
public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public section
open MeasureTheory ProbabilityTheory
namespace APSS

/-- The law of the independent pairs of rows obtained by taking two copies
of an entire matrix. No identical distribution across rows is required. -/
theorem independent_row_pair_law {Ω ι E : Type*} [MeasurableSpace Ω]
    [Fintype ι] [MeasurableSpace E] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (R : ι → Ω → E) (hR : ∀ i, Measurable (R i)) (hind : iIndepFun R μ) :
    (μ.prod μ).map (fun w : Ω × Ω => fun i => (R i w.1, R i w.2)) =
      Measure.pi (fun i => (μ.map (R i)).prod (μ.map (R i))) := by
  let Q : Ω → ι → E := fun ω i => R i ω
  let ν : ι → Measure E := fun i => μ.map (R i)
  have hQ : Measurable Q := measurable_pi_iff.mpr hR
  have hν (i : ι) : IsProbabilityMeasure (ν i) :=
    Measure.isProbabilityMeasure_map (hR i).aemeasurable
  haveI : ∀ i, IsProbabilityMeasure (ν i) := hν
  have hLaw : μ.map Q = Measure.pi ν := hind.map_fun_eq_pi_map (fun i => (hR i).aemeasurable)
  let e := MeasurableEquiv.arrowProdEquivProdArrow E E ι
  have hp := measurePreserving_arrowProdEquivProdArrow E E ι ν ν
  have hp' := MeasurePreserving.symm e hp
  have he : (fun w : Ω × Ω => fun i => (R i w.1, R i w.2)) =
      e.symm ∘ Prod.map Q Q := by
    rfl
  rw [he, ← Measure.map_map e.symm.measurable (hQ.prodMap hQ),
    ← Measure.map_prod_map μ μ hQ hQ, hLaw]
  exact hp'.map_eq

/-- The independent-copy symmetry for every measurable functional of the
pair of row arrays. In particular, G can depend on all test vectors at once. -/
theorem independent_row_swap_integral {Ω ι E : Type*} [MeasurableSpace Ω]
    [Fintype ι] [MeasurableSpace E] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (R : ι → Ω → E) (hR : ∀ i, Measurable (R i)) (hind : iIndepFun R μ)
    (σ : ι → Bool) (G : (ι → E × E) → ℝ) (hG : Measurable G) :
    (∫ w : Ω × Ω, G (fun i => if σ i then (R i w.2, R i w.1)
      else (R i w.1, R i w.2)) ∂(μ.prod μ)) =
    ∫ w : Ω × Ω, G (fun i => (R i w.1, R i w.2)) ∂(μ.prod μ) := by
  let P : Ω × Ω → ι → E × E := fun w i => (R i w.1, R i w.2)
  let ν : ι → Measure E := fun i => μ.map (R i)
  haveI : ∀ i, IsProbabilityMeasure (ν i) := fun i =>
    Measure.isProbabilityMeasure_map (hR i).aemeasurable
  let T : (ι → E × E) → (ι → E × E) :=
    fun z i => if σ i then (z i).swap else z i
  have hP : Measurable P := measurable_pi_iff.mpr fun i =>
    ((hR i).comp measurable_fst).prodMk ((hR i).comp measurable_snd)
  have hp := independent_row_pair_law μ R hR hind
  have ht := row_swap_preserving ν σ
  have hmap : (μ.prod μ).map (T ∘ P) = (μ.prod μ).map P := by
    rw [← Measure.map_map ht.measurable hP, hp, ht.map_eq]
  have H₁ := integral_map (μ := μ.prod μ) (ht.measurable.comp hP).aemeasurable
    hG.aestronglyMeasurable
  have H₂ := integral_map (μ := μ.prod μ) hP.aemeasurable hG.aestronglyMeasurable
  rw [hmap] at H₁
  exact H₁.symm.trans H₂

#print axioms independent_row_pair_law
#print axioms independent_row_swap_integral
end APSS
