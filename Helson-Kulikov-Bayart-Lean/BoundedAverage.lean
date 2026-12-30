import AngleSplit

noncomputable section
namespace Helson
open MeasureTheory

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [TopologicalSpace X] [TopologicalSpace Y] [BorelSpace X] [BorelSpace Y]
  [SecondCountableTopology X] [SecondCountableTopology Y]

omit [SecondCountableTopology X] in
theorem bounded_cont_int {μ : Measure X} [IsFiniteMeasure μ]
    {f : X → ℝ} (cf : Continuous f) {C : ℝ} (hf : ∀ x, ‖f x‖ ≤ C) :
    Integrable f μ :=
  (integrable_const C).mono' cf.aestronglyMeasurable (Filter.Eventually.of_forall hf)

omit [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology Y] in
theorem bounded_param (ν : Measure Y) [IsProbabilityMeasure ν]
    (f : X → Y → ℝ) (cf : Continuous (Function.uncurry f))
    {C : ℝ} (hf : ∀ x y, ‖f x y‖ ≤ C) :
    Continuous (fun x => ∫ y, f x y ∂ν) ∧
      ∀ x, ‖∫ y, f x y ∂ν‖ ≤ C := by
  constructor
  · refine continuous_iff_continuousAt.mpr fun x => ?_
    apply continuousAt_of_dominated (bound := fun _ => C) _ _ (integrable_const _)
    · exact Filter.Eventually.of_forall fun y =>
        (cf.comp (continuous_id.prodMk continuous_const)).continuousAt
    · exact Filter.Eventually.of_forall fun z =>
        (cf.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun z => Filter.Eventually.of_forall (hf z)
  intro x
  have h := norm_integral_le_of_norm_le (integrable_const (μ := ν) C)
    (f := f x) (Filter.Eventually.of_forall (hf x))
  simpa using h

theorem cons_cont {n : ℕ} {α : Type*} [TopologicalSpace α] {Z : Type*} [TopologicalSpace Z]
    {a : Z → α} {b : Z → (Fin n → α)} (ca : Continuous a) (cb : Continuous b) :
    Continuous (fun x => (Fin.cons (a x) (b x) : Fin (n+1) → α)) := by
  apply continuous_pi
  intro i
  cases i using Fin.cases with
  | zero => simpa using ca
  | succ i => simpa using (continuous_apply i).comp cb

theorem cons_add_vec {n : ℕ} (a b : ℝ) (t u : Fin n → ℝ) :
    (Fin.cons a t : Fin (n+1) → ℝ) + Fin.cons b u = Fin.cons (a+b) (t+u) := by
  funext i
  cases i using Fin.cases <;> simp

#print axioms bounded_cont_int
#print axioms bounded_param
#print axioms cons_cont
#print axioms cons_add_vec
end Helson
