import MeasurableBands
noncomputable section
namespace Helson
open MeasureTheory Real UnitAddTorus
attribute [local instance] Real.fact_zero_lt_one
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
variable {n : ℕ} {p s : ℝ} {B : (Fin n → ℂ) → ℂ}

theorem form_indicator {E : Set (Fin n → ℂ)}
    (inv : ∀ (x : Phase n) y, phaseSpin x y ∈ E ↔ y ∈ E)
    (d : Mode n → ℝ) (y : Fin n → ℂ) :
    sliceForm d (E.indicator B) y = E.indicator (sliceForm d B) y := by
  classical
  by_cases h : y ∈ E
  · have he : rawSlice (E.indicator B) y = rawSlice B y := by
      funext x
      exact Set.indicator_of_mem ((inv x y).mpr h) B
    rw [Set.indicator_of_mem h,sliceForm,he]
    rfl
  · have he : rawSlice (E.indicator B) y = fun _ => 0 := by
      funext x
      exact Set.indicator_of_not_mem (mt (inv x y).mp h) B
    rw [Set.indicator_of_not_mem h,sliceForm,he]
    simp [mFourierCoeff]

theorem cut_energy {d : ℝ} (hp : 1 < p) (hs : 0 < s) (hd : 0 < d)
    (mb : Measurable B) (ib : Integrable (fun y => ‖B y‖^2) (bergmanLaw n p))
    {E : Set (Fin n → ℂ)} (me : MeasurableSet E)
    (inv : ∀ (x : Phase n) y, phaseSpin x y ∈ E ↔ y ∈ E) :
    spinEnergy p s B ≤ (1+d)*(∫ y in Eᶜ, ‖B y‖^2 ∂bergmanLaw n p) +
      (1+d⁻¹)*(∑ j : Fin n, ∫ y in E, sliceForm (fun k => damping s (k j)) B y
        ∂bergmanLaw n p) := by
  classical
  have hi : Integrable (fun y => ‖E.indicator B y‖^2) (bergmanLaw n p) := by
    have eq : (fun y => ‖E.indicator B y‖^2) = E.indicator (fun y => ‖B y‖^2) := by
      funext y
      by_cases h : y ∈ E <;> simp [Set.indicator,h]
    rw [eq]
    exact ib.indicator me
  have h := raw_disk_split hp hs hd mb (mb.indicator me) ib hi
  have he : (fun y => ‖B y - E.indicator B y‖^2) = Eᶜ.indicator (fun y => ‖B y‖^2) := by
    funext y
    by_cases hy : y ∈ E <;> simp [Set.indicator,hy]
  rw [he,integral_indicator me.compl] at h
  have e (j : Fin n) : coordEnergy p s j (E.indicator B) =
      ∫ y in E, sliceForm (fun k => damping s (k j)) B y ∂bergmanLaw n p := by
    unfold coordEnergy
    rw [← integral_indicator me]
    exact integral_congr_ae (Filter.Eventually.of_forall fun y => form_indicator inv _ y)
  simp_rw [e] at h
  exact h

#print axioms cut_energy
end Helson
