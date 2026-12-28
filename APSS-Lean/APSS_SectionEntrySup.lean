import APSS_SectionEquality
open Set MeasureTheory Filter
open scoped BigOperators ENNReal
namespace APSS
noncomputable section

/-- Entry maximum on the first n rows and columns (zero for the empty section). -/
def sectionEntrySup (A : ℕ → ℕ → ℝ) (n : ℕ) : ℝ≥0∞ :=
  ⨆ i : Fin n, ⨆ j : Fin n, ENNReal.ofReal |A i j|

theorem sectionEntrySup_mono (A : ℕ → ℕ → ℝ) :
    Monotone (sectionEntrySup A) := by
  intro n k hnk
  apply iSup_le
  intro i
  apply iSup_le
  intro j
  exact le_iSup_of_le (Fin.castLE hnk i) (le_iSup_of_le (Fin.castLE hnk j) le_rfl)

theorem sectionEntrySup_eq (A : ℕ → ℕ → ℝ) :
    (⨆ n, sectionEntrySup A n) = ⨆ i : ℕ, ⨆ j : ℕ, ENNReal.ofReal |A i j| := by
  apply le_antisymm
  · exact iSup_le fun _ => iSup_le fun i => iSup_le fun j =>
      le_iSup_of_le (i : ℕ) (le_iSup_of_le (j : ℕ) le_rfl)
  · apply iSup_le
    intro i
    apply iSup_le
    intro j
    let k := max i j+1
    have hi : i < k := Nat.lt_succ_of_le (le_max_left i j)
    have hj : j < k := Nat.lt_succ_of_le (le_max_right i j)
    exact le_iSup_of_le k (le_iSup_of_le (⟨i,hi⟩ : Fin k)
      (le_iSup_of_le (⟨j,hj⟩ : Fin k) le_rfl))

theorem sectionEntrySup_measurable {Ω : Type*} [MeasurableSpace Ω]
    (X : ℕ → ℕ → Ω → ℝ) (hX : ∀ i j, Measurable (X i j)) (n : ℕ) :
    Measurable (fun ω => sectionEntrySup (fun i j => X i j ω) n) :=
  Measurable.iSup (fun i : Fin n => Measurable.iSup (fun j : Fin n => (continuous_abs.measurable.comp (hX i j)).ennreal_ofReal))

/-- Exact monotone-convergence passage for L in the regime p≤2≤q. -/
theorem sectionEntrySup_lintegral {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : ℕ → ℕ → Ω → ℝ) (hX : ∀ i j, Measurable (X i j)) :
    (⨆ n : ℕ, ∫⁻ ω, sectionEntrySup (fun i j => X i j ω) n ∂μ) =
      ∫⁻ ω, (⨆ i : ℕ, ⨆ j : ℕ, ENNReal.ofReal |X i j ω|) ∂μ := by
  have h := lintegral_iSup (μ := μ) (f := fun n ω => sectionEntrySup (fun i j => X i j ω) n)
    (sectionEntrySup_measurable X hX) (fun n k hnk ω => sectionEntrySup_mono (fun i j => X i j ω) hnk)
  rw [← h]
  simp_rw [sectionEntrySup_eq]

#print axioms sectionEntrySup_mono
#print axioms sectionEntrySup_eq
#print axioms sectionEntrySup_measurable
#print axioms sectionEntrySup_lintegral
end
end APSS
