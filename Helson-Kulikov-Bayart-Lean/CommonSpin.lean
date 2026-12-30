import Means

noncomputable section
namespace Helson
open MeasureTheory Finset
open scoped Real

def commonOverlap {n : ℕ} (p : ℝ) (r : (Fin n → ℂ) → ℝ) :=
  ∫ y, Real.sqrt (r y) *
    ((∫ t in Set.Icc (-π) π, Real.sqrt (r (spin (fun _ => t) y))) / (2*π)) ∂bergmanLaw n p

/-- Integrability on a product for a family of measure preserving maps. -/
theorem integrable_family {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {ν : Measure ℝ} [IsFiniteMeasure ν] (r : X → ℝ) (mr : Measurable r) (ir : Integrable r μ)
    (T : ℝ → X → X) (mt : Measurable (Function.uncurry T))
    (ht : ∀ t, MeasurePreserving (T t) μ μ) :
    Integrable (fun x => r (T x.1 x.2)) (ν.prod μ) := by
  apply (integrable_prod_iff (mr.comp mt).aestronglyMeasurable).mpr
  constructor
  · filter_upwards with t
    exact ((ht t).integrable_comp ir.aestronglyMeasurable).mpr ir
  · have he (t : ℝ) : (∫ y, ‖r (T t y)‖ ∂μ) = ∫ y, ‖r y‖ ∂μ := by
      have e := integral_map (ht t).measurable.aemeasurable
        (mr.norm.aestronglyMeasurable (μ := Measure.map (T t) μ))
      rw [(ht t).map_eq] at e
      exact e.symm
    change Integrable (fun t => ∫ y, ‖r (T t y)‖ ∂μ) ν
    simp_rw [he]
    exact integrable_const _

theorem common_factor {n : ℕ} {p : ℝ} (hp : 1 < p) (g : Fin n → ℂ → ℝ)
    (mg : ∀ j, Measurable (g j)) (ng : ∀ j, ∫ z, g j z ∂bergman p = 1)
    (hg : ∀ j z, 0 ≤ g j z) :
    commonOverlap p (tensorDensity g) =
      (∫ t in Set.Icc (-π) π, ∏ j, affinity p (g j) t) / (2*π) := by
  letI := bergman_probability hp
  letI := bergman_law_probability n hp
  let ν : Measure ℝ := volume.restrict (Set.Icc (-π) π)
  letI : IsFiniteMeasure ν := by unfold ν; infer_instance
  let r := tensorDensity g
  have mr : Measurable r := Finset.measurable_prod univ
    (fun j _ => (mg j).comp (measurable_pi_apply j))
  have ir : Integrable r (bergmanLaw n p) := by
    by_contra hh
    exact zero_ne_one ((integral_undef hh).symm.trans (tensor_mass hp g ng))
  have hr (y : Fin n → ℂ) : 0 ≤ r y := prod_nonneg fun j _ => hg j _
  let T := fun t : ℝ => spin (n := n) (fun _ => t)
  have mt : Measurable (Function.uncurry T) := by
    apply measurable_pi_lambda
    intro j
    unfold Function.uncurry T spin
    fun_prop
  let F := fun t y => Real.sqrt (r y) * Real.sqrt (r (T t y))
  have hi : Integrable (Function.uncurry F) (ν.prod (bergmanLaw n p)) := by
    have ha := integrable_family (ν := ν) r mr ir (fun _ => id) measurable_snd
      (fun _ => MeasurePreserving.id _)
    have hb := integrable_family (ν := ν) r mr ir T mt
      (fun t => spin_bergman hp (fun _ => t))
    apply (ha.add hb).mono' ((mr.comp measurable_snd).sqrt.mul (mr.comp mt).sqrt).aestronglyMeasurable
    filter_upwards with x
    change ‖Real.sqrt (r x.2) * Real.sqrt (r (T x.1 x.2))‖ ≤ r x.2 + r (T x.1 x.2)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
    nlinarith [Real.sq_sqrt (hr x.2), Real.sq_sqrt (hr (T x.1 x.2)), hr x.2, hr (T x.1 x.2),
      sq_nonneg (Real.sqrt (r x.2) - Real.sqrt (r (T x.1 x.2)))]
  have he (t : ℝ) : (∫ y, F t y ∂bergmanLaw n p) = ∏ j, affinity p (g j) t := by
    let H := fun j z => Real.sqrt (g j z) * Real.sqrt (g j (turn t z))
    apply Eq.trans _ (product_integral (bergman p) H)
    apply integral_congr_ae
    filter_upwards with y
    change Real.sqrt (∏ j, g j (y j)) * Real.sqrt (∏ j, g j (turn t (y j))) = _
    rw [sqrt_product _ (fun j => hg j _), sqrt_product _ (fun j => hg j _), ← prod_mul_distrib]
  have h := integral_integral_swap hi
  simp_rw [he] at h
  unfold commonOverlap
  rw [show (∫ t in Set.Icc (-π) π, ∏ j, affinity p (g j) t) =
      ∫ y, (∫ t, F t y ∂ν) ∂bergmanLaw n p from h, ← integral_div]
  apply integral_congr_ae
  filter_upwards with y
  unfold F T r ν
  rw [integral_const_mul, mul_div_assoc]

#print axioms integrable_family
#print axioms common_factor
end Helson
