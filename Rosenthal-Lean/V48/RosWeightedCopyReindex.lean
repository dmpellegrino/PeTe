import RosWeightedCopyConcentration
open Finset
namespace RosWeighted
noncomputable section
variable {I X Q : Type}

def copyToRow : CopySample I X Q ≃ RowSample I X Q where
  toFun ω := (fun i => (ω.1 i).symm,fun t => ω.2 (t.1,(ω.1 t.1).symm t.2))
  invFun ω := (fun i => (ω.1 i).symm,fun t => ω.2 (t.1,(ω.1 t.1).symm t.2))
  left_inv ω := by
    apply Prod.ext
    · funext i; simp
    · funext t; simp
  right_inv ω := by
    apply Prod.ext
    · funext i; simp
    · funext t; simp

variable {E : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X] [Nonempty X]
    [Fintype Q] [DecidableEq Q] [SeminormedAddCommGroup E]

theorem copyRow_eq_sampledRow (v : I → X → Q → E) (ω : CopySample I X Q) (s : X) :
    copyRow v ω s = sampledRow v (copyToRow ω) s := rfl

theorem copy_empirical_expectation (v : I → X → Q → E) (f : E → ℝ) (s : X) :
    (∑ ω : CopySample I X Q, rowAverage f (copyRow v ω))/
      (Fintype.card (CopySample I X Q):ℝ) =
    (∑ ω : CopySample I X Q, f (copyRow v ω s))/
      (Fintype.card (CopySample I X Q):ℝ) := by
  classical
  have h1 := (copyToRow (I := I) (X := X) (Q := Q)).sum_comp
    (fun ω => (∑ r : X, f (sampledRow v ω r))/(Fintype.card X:ℝ))
  have h2 := (copyToRow (I := I) (X := X) (Q := Q)).sum_comp
    (fun ω => f (sampledRow v ω s))
  simp only [← copyRow_eq_sampledRow] at h1 h2
  unfold rowAverage
  rw [h1,h2]
  exact empirical_expectation_single_row v f s

#print axioms copyToRow
#print axioms copy_empirical_expectation
end
end RosWeighted
