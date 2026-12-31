import RosWeightedNetTransfer
open Finset
namespace RosWeighted
noncomputable section

abbrev RowSample (I X Q : Type) := (I → Equiv.Perm X) × (I × X → Q)

def sampleRowPerm {I X Q : Type} (rho : Equiv.Perm X) : RowSample I X Q ≃ RowSample I X Q where
  toFun ω := (fun i => rho.trans (ω.1 i),fun t => ω.2 (t.1,rho t.2))
  invFun ω := (fun i => rho.symm.trans (ω.1 i),fun t => ω.2 (t.1,rho.symm t.2))
  left_inv ω := by
    apply Prod.ext
    · funext i; ext x
      simp
    · funext t
      simp
  right_inv ω := by
    apply Prod.ext
    · funext i; ext x
      simp
    · funext t
      simp

variable {I X Q E : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X] [Nonempty X] [Fintype Q]
    [AddCommMonoid E]

def sampledRow (v : I → X → Q → E) (ω : RowSample I X Q) (s : X) : E :=
  ∑ i, v i (ω.1 i s) (ω.2 (i,s))

theorem sampledRow_perm (v : I → X → Q → E) (rho : Equiv.Perm X)
    (ω : RowSample I X Q) (s : X) :
    sampledRow v (sampleRowPerm rho ω) s = sampledRow v ω (rho s) := rfl

theorem row_expectations_equal (v : I → X → Q → E) (f : E → ℝ) (s t : X) :
    ∑ ω : RowSample I X Q, f (sampledRow v ω s) =
      ∑ ω : RowSample I X Q, f (sampledRow v ω t) := by
  classical
  let rho := Equiv.swap s t
  have h := (sampleRowPerm (I := I) (Q := Q) rho).sum_comp
    (fun ω => f (sampledRow v ω s))
  simpa [sampledRow_perm,rho] using h.symm

theorem empirical_expectation_single_row (v : I → X → Q → E) (f : E → ℝ) (s : X) :
    (∑ ω : RowSample I X Q, (∑ x : X, f (sampledRow v ω x))/(Fintype.card X:ℝ)) /
      (Fintype.card (RowSample I X Q):ℝ) =
    (∑ ω : RowSample I X Q, f (sampledRow v ω s))/(Fintype.card (RowSample I X Q):ℝ) := by
  classical
  have hX : (Fintype.card X:ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  congr 1
  rw [← sum_div,sum_comm]
  simp_rw [row_expectations_equal v f _ s]
  rw [sum_const,nsmul_eq_mul]
  field_simp

#print axioms sampledRow_perm
#print axioms empirical_expectation_single_row
end
end RosWeighted
