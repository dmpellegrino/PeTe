import TimedCut
noncomputable section
namespace Helson
open MeasureTheory Real Set
open scoped Classical

theorem weighted_window {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]
    {T A : ℝ} (ha : T ≤ A) {D w : X → ℝ}
    (md : Measurable D) (mw : Measurable w) (hw : ∀ x, 0 ≤ w x)
    (hi : Integrable (fun x => max (D x-A) 0 * w x) μ) :
    let g := fun t => ∫ x, if A ≤ t ∧ t < D x then w x else 0 ∂μ
    IntegrableOn g (Ici T) ∧ (∫ t in Ici T, g t) = ∫ x, max (D x-A) 0 * w x ∂μ := by
  let ν := (volume : Measure ℝ).restrict (Ici T)
  let f := fun x (t : ℝ) => if A ≤ t ∧ t < D x then w x else 0
  have hm : Measurable f.uncurry := by
    unfold Function.uncurry f
    exact Measurable.ite ((measurableSet_le measurable_const measurable_snd).inter
      (measurableSet_lt measurable_snd (md.comp measurable_fst))) (mw.comp measurable_fst)
      measurable_const
  have e (x) : f x = (Ico A (D x)).indicator (fun _ => w x) := by
    funext t
    simp [f,indicator]
  have sub (x) : Ico A (D x) ⊆ Ici T := fun _ h => ha.trans h.1
  have eq (x) : (∫ t, f x t ∂ν) = max (D x-A) 0 * w x := by
    rw [e,integral_indicator measurableSet_Ico,setIntegral_const,smul_eq_mul]
    unfold ν Measure.real
    rw [Measure.restrict_apply measurableSet_Ico,inter_eq_self_of_subset_left (sub x)]
    exact congrArg (fun r : ℝ => r * w x) (volume_real_Ico (a := A) (b := D x))
  have hf : Integrable f.uncurry (μ.prod ν) := by
    apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
    constructor
    · filter_upwards with x
      change Integrable (f x) ν
      rw [e,integrable_indicator_iff measurableSet_Ico]
      apply integrableOn_const.mpr
      right
      unfold ν
      rw [Measure.restrict_apply measurableSet_Ico,inter_eq_self_of_subset_left (sub x)]
      exact measure_Ico_lt_top
    · apply hi.congr
      filter_upwards with x
      change max (D x-A) 0 * w x = ∫ t, ‖f x t‖ ∂ν
      rw [← eq]
      apply integral_congr_ae
      filter_upwards with t
      exact (Real.norm_of_nonneg (by unfold f; split; exact hw x; exact le_rfl : 0 ≤ f x t)).symm
  refine ⟨hf.integral_prod_right,?_⟩
  change (∫ t, ∫ x, f x t ∂μ ∂ν) = _
  rw [← integral_integral_swap (f := f) hf]
  simp_rw [eq]

namespace ClockData
variable {n : ℕ} {p : ℝ} (a : ClockData n p)

def weight (hp : 1 < p) (G : DiskHilbert (n+1) p) (i : Fin (n+1)) (y : Fin (n+1) → ℂ) :=
  if y i ∈ a.exc i then 0 else ‖a.residual hp G i y‖^2

def window (hp : 1 < p) (G : DiskHilbert (n+1) p) (i : Fin (n+1)) (y : Fin (n+1) → ℂ) :=
  max (a.depth (y i) - a.onset i) 0 * a.weight hp G i y

theorem loss_eq (hp : 1 < p) (G : DiskHilbert (n+1) p) (i : Fin (n+1)) (t : ℝ) :
    a.loss hp G i t = ∫ y, if a.onset i ≤ t ∧ t < a.depth (y i) then a.weight hp G i y
      else 0 ∂bergmanLaw (n+1) p := by
  letI := bergman_law_probability (n+1) hp
  let Z := a.residual hp G i
  change (if a.onset i ≤ t then (1:ℝ) else 0) * ‖coordCut i (a.outside_meas i t) Z‖^2 = _
  rw [lp_sq_integral,← integral_const_mul]
  apply integral_congr_ae
  unfold coordCut
  filter_upwards [mask_ae ((a.outside_meas i t).preimage (measurable_pi_apply i)) Z] with y h
  rw [h]
  by_cases ht : a.onset i ≤ t <;> by_cases hy : t < a.depth (y i) <;>
    by_cases he : y i ∈ a.exc i <;> simp [ht,hy,he,weight,indicator,outside,Z]

theorem loss_integral (hp : 1 < p) (G : DiskHilbert (n+1) p) (i : Fin (n+1))
    (hi : Integrable (a.window hp G i) (bergmanLaw (n+1) p)) :
    IntegrableOn (a.loss hp G i) (Ici a.start) ∧
    (∫ t in Ici a.start, a.loss hp G i t) = ∫ y, a.window hp G i y ∂bergmanLaw (n+1) p := by
  letI := bergman_law_probability (n+1) hp
  have mw : Measurable (a.weight hp G i) :=
    Measurable.ite ((a.exc_meas i).preimage (measurable_pi_apply i)) measurable_const
      ((Lp.stronglyMeasurable (a.residual hp G i)).measurable.norm.pow_const 2)
  have hw (y) : 0 ≤ a.weight hp G i y := by unfold weight; split <;> positivity
  rw [funext (a.loss_eq hp G i)]
  exact weighted_window (show a.start ≤ a.onset i from le_max_left _ _)
    (a.depth_meas.comp (measurable_pi_apply i)) mw hw hi

#print axioms loss_integral
end ClockData
end Helson
