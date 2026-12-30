import PolynomialData

noncomputable section
namespace Helson
open MeasureTheory

theorem cons_preserving {p : ℝ} (hp : 1 < p) (n : ℕ) :
    MeasurePreserving (fun zy : ℂ × (Fin n → ℂ) => (Fin.cons zy.1 zy.2 : Fin (n+1) → ℂ))
      ((bergman p).prod (bergmanLaw n p)) (bergmanLaw (n+1) p) := by
  letI := bergman_probability hp
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℂ) 0
  have he : MeasurePreserving e (bergmanLaw (n+1) p) ((bergman p).prod (bergmanLaw n p)) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => bergman p) 0
  have h : (fun zy : ℂ × (Fin n → ℂ) => (Fin.cons zy.1 zy.2 : Fin (n+1) → ℂ)) = e.symm := by
    funext zy
    exact (Fin.insertNth_zero' zy.1 zy.2).symm
  rw [h]
  exact he.symm e

theorem head_marginal {p : ℝ} (hp : 1 < p) {n : ℕ} (q : (Fin (n+1) → ℂ) → ℝ)
    (cq : Continuous q) (z : ℂ) :
    coordDensity p q 0 z = ∫ y : Fin n → ℂ, q (Fin.cons z y) ∂bergmanLaw n p := by
  letI := bergman_probability hp
  letI := bergman_law_probability n hp
  let T := fun zy : ℂ × (Fin n → ℂ) => (Fin.cons zy.1 zy.2 : Fin (n+1) → ℂ)
  have ht : MeasurePreserving T ((bergman p).prod (bergmanLaw n p)) (bergmanLaw (n+1) p) :=
    cons_preserving hp n
  have c : Continuous (fun y : Fin (n+1) → ℂ => q (Function.update y 0 z)) :=
    cq.comp (continuous_id.update 0 continuous_const)
  have e := integral_map ht.measurable.aemeasurable (c.measurable.aestronglyMeasurable
    (μ := Measure.map T ((bergman p).prod (bergmanLaw n p))))
  rw [ht.map_eq] at e
  have h (zy : ℂ × (Fin n → ℂ)) : Function.update (T zy) 0 z = Fin.cons z zy.2 := by
    funext i
    cases i using Fin.cases with
    | zero => simp
    | succ i => simp [T]
  refine e.trans ?_
  simp_rw [h]
  rw [integral_fun_snd (fun y : Fin n → ℂ => q (Fin.cons z y))]
  simp

#print axioms cons_preserving
#print axioms head_marginal
end Helson
