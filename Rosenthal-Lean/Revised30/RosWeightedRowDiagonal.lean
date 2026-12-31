import RosWeightedPhaseConcentration
open Finset
namespace RosWeighted
noncomputable section
variable {I X Q : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
    [Nonempty X] [Fintype Q] [DecidableEq Q] [Nonempty Q]

theorem column_expectation_row_eq (g : X → ℝ) (i : I) (s t : X) :
    ∑ ω : RowSample I X Q, g (ω.1 i s) =
      ∑ ω : RowSample I X Q, g (ω.1 i t) := by
  classical
  let rho := Equiv.swap s t
  have h := (sampleRowPerm (I := I) (Q := Q) rho).sum_comp (fun ω => g (ω.1 i s))
  simpa [sampleRowPerm,rho] using h.symm

theorem column_expectation (g : X → ℝ) (i : I) (s : X) :
    (∑ ω : RowSample I X Q, g (ω.1 i s))/(Fintype.card (RowSample I X Q):ℝ) =
      (∑ x : X, g x)/(Fintype.card X:ℝ) := by
  classical
  have hX : (0:ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
  have hΩ : (0:ℝ) < Fintype.card (RowSample I X Q) := by exact_mod_cast Fintype.card_pos
  have h : (∑ t : X, ∑ ω : RowSample I X Q, g (ω.1 i t)) =
      (Fintype.card X:ℝ)*(∑ ω : RowSample I X Q, g (ω.1 i s)) := by
    simp_rw [column_expectation_row_eq (Q := Q) g i _ s]
    simp [nsmul_eq_mul]
  rw [sum_comm] at h
  simp_rw [Equiv.sum_comp _ g] at h
  rw [sum_const,nsmul_eq_mul,card_univ] at h
  apply (div_eq_div_iff hΩ.ne' hX.ne').mpr
  simpa only [mul_comm] using h.symm

#print axioms column_expectation
end
end RosWeighted
