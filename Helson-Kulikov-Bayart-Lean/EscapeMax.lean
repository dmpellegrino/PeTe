import EscapeClock
noncomputable section
namespace Helson
open MeasureTheory Real Set
open scoped Classical
variable {n : ℕ} {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

def floorMax (a : ℝ) (f : Fin n → X → ℝ) (x : X) :=
  Finset.univ.fold max a (fun j => f j x)

omit [MeasurableSpace X] in
theorem floorMax_ge (a : ℝ) (f : Fin n → X → ℝ) (x : X) :
    a ≤ floorMax a f x ∧ ∀ j, f j x ≤ floorMax a f x := by
  suffices h : ∀ s : Finset (Fin n), a ≤ s.fold max a (fun j => f j x) ∧
      ∀ j ∈ s, f j x ≤ s.fold max a (fun j => f j x) from
    ⟨(h _).1,fun j => (h _).2 j (Finset.mem_univ j)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.fold_insert hi]
    refine ⟨le_max_of_le_right ih.1,?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl|h
    · exact le_max_left _ _
    exact le_max_of_le_right (ih.2 j h)

theorem floorMax_data (a : ℝ) (f : Fin n → X → ℝ)
    (mf : ∀ j, Measurable (f j)) (hf : ∀ j, Integrable (f j) μ) :
    Measurable (floorMax a f) ∧ Integrable (floorMax a f) μ := by
  suffices h : ∀ s : Finset (Fin n), Measurable (fun x => s.fold max a (fun j => f j x)) ∧
      Integrable (fun x => s.fold max a (fun j => f j x)) μ from h Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨measurable_const,integrable_const _⟩
  | @insert i s hi ih =>
    simp_rw [Finset.fold_insert hi]
    exact ⟨(mf i).max ih.1,(hf i).sup ih.2⟩

def radialDepth (z : ℂ) := max 0 (-log (1-‖z‖^2))

def escapeValue (p R : ℝ) (g : Fin n → ℂ → ℝ) (w : Fin n → ℂ) (j : Fin n)
    (y : Fin n → ℂ) :=
  if y j ∈ escapeSet p (g j) (w j) 4 then radialDepth (y j)
  else if R < diskK w j then clockRank (log (diskK w j)) else 0

def escapeW (p R : ℝ) (g : Fin n → ℂ → ℝ) (w : Fin n → ℂ) :=
  floorMax (log (cutoff R)/2) (escapeValue p R g w)

theorem escapeW_data {p R : ℝ} {g : Fin n → ℂ → ℝ} (mg : ∀ j, Measurable (g j))
    (w : Fin n → ℂ) {ν : Measure (Fin n → ℂ)} [IsProbabilityMeasure ν]
    (hi : ∀ j, Integrable (fun y => radialDepth (y j)) ν) :
    Measurable (escapeW p R g w) ∧ Integrable (escapeW p R g w) ν := by
  apply floorMax_data
  · intro j
    unfold escapeValue
    apply Measurable.ite ((escape_meas p (mg j) (w j) 4).preimage (measurable_pi_apply j))
    · unfold radialDepth
      fun_prop
    exact measurable_const
  intro j
  have hm : MeasurableSet {y : Fin n → ℂ | y j ∈ escapeSet p (g j) (w j) 4} := (escape_meas p (mg j) (w j) 4).preimage (measurable_pi_apply j)
  let c := if R < diskK w j then clockRank (log (diskK w j)) else 0
  apply (((hi j).indicator hm).add ((integrable_const c).indicator hm.compl)).congr
  filter_upwards with y
  by_cases h : y j ∈ escapeSet p (g j) (w j) 4 <;> simp [Set.indicator,escapeValue,h,c]

#print axioms escapeW_data
end Helson
