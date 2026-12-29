import Qudit_V10_MainTheorem
namespace QuditMainIntegration
open Classical QuditExponentSelection QuditExponentDeduction QuditMatrixLeft QuditAmplification QuditLemma31.HS
noncomputable section
open scoped BigOperators
attribute [local instance 10000] decEqUniform
set_option maxHeartbeats 150000
variable {d N h : ℕ}
set_option maxHeartbeats 400000
open scoped InnerProductSpace InnerProduct
variable {n K q : ℕ}
abbrev Slots (n q d : ℕ) := Supports (Fin n) d × (Fin d → Fin q)

/-- Refinement retains the set of occupied sites. -/
def refineWords (a : Fin N ↪ Slots n q d) (g : Fin q × Fin h ↪ Alphabet K) :
    (Fin N × (Fin d → Fin h)) ↪ DegreeWords (Fin n) (Alphabet K) d where
  toFun x := groupedEquiv ((a x.1).1, fun j => g ((a x.1).2 j, x.2 j))
  inj' := by
    intro x y e
    have p := groupedEquiv.injective e
    have hs := congrArg Prod.fst p
    have r := congrArg Prod.snd p
    have t : ∀ j, ((a x.1).2 j,x.2 j) = ((a y.1).2 j,y.2 j) :=
      fun j => g.injective (congrFun r j)
    exact Prod.ext (a.injective (Prod.ext hs
      (funext fun i => congrArg Prod.fst (t i)))) (funext fun i => congrArg Prod.snd (t i))

theorem refine_card (a : Fin N ↪ Slots n q d) (g : Fin q × Fin h ↪ Alphabet K) :
    (Finset.univ.map (refineWords a g)).card = N*h^d := by simp

theorem groups_exist (K q : ℕ) :
    Nonempty (Fin q × Fin ((K^2-1)/q) ↪ Alphabet K) := by
  apply Function.Embedding.nonempty_of_card_le
  simp only [Fintype.card_prod,Fintype.card_fin]
  exact Nat.mul_div_le _ _

variable {ι : Type} [Fintype ι]
def synth (X : LocalBasis K n) (e : ι ↪ DegreeWords (Fin n) (Alphabet K) d)
    (u : ι → ℂ) : Op (Fin n → Fin K) :=
  ∑ i, u i • tensorWord X (e i).val

variable [Nonempty (Fin K)] (X : LocalBasis K n) (hX : BasisValid X)
    (e : ι ↪ DegreeWords (Fin n) (Alphabet K) d) (u : ι → ℂ)
include hX
theorem synth_coeff (i : ι) : coeff X (synth X e u) (e i).val = u i := by
  have ho := (word_orthonormal X hX).comp (fun j => (e j).val)
    (Subtype.val_injective.comp e.injective)
  rw [coeff,hsInner,synth,matrixHS_sum]
  simp_rw [matrixHS_smul]
  exact ho.inner_right_fintype u i

theorem synth_zero (w : Fin n → Option (Alphabet K))
    (hw : ∀ j, w ≠ (e j).val) : coeff X (synth X e u) w = 0 := by
  rw [coeff,hsInner,synth,matrixHS_sum,inner_sum]
  apply Finset.sum_eq_zero
  intro j _
  rw [matrixHS_smul,inner_smul_right,(word_orthonormal X hX).2 (hw j),mul_zero]

theorem synth_exact : ExactDegree X (synth X e u) d := by
  intro w hw
  apply synth_zero X hX e u w
  intro j hj
  exact hw (hj.symm ▸ (e j).property)

theorem synth_positive (i : ι) (hi : u i ≠ 0) : 0 < ‖synth X e u‖ := by
  apply norm_pos_iff.mpr
  intro hz
  have hh := synth_coeff X hX e u i
  have matrixHS_zero : matrixHS (0 : Op (Fin n → Fin K)) = 0 := by
    ext ⟨j,k⟩
    simp [matrixHS_apply]
  rw [hz, coeff, hsInner, matrixHS_zero, inner_zero_right] at hh
  exact hi hh.symm

theorem synth_out (w : DegreeWords (Fin n) (Alphabet K) d)
    (hw : w ∉ Finset.univ.map e) : coeff X (synth X e u) w.val = 0 := by
  apply synth_zero X hX e u
  intro i hi
  exact hw (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,Subtype.ext hi.symm⟩)

theorem synth_in (r : ℝ) (hu : ∀ i, ‖u i‖ = r)
    (w : DegreeWords (Fin n) (Alphabet K) d)
    (hw : w ∈ Finset.univ.map e) : ‖coeff X (synth X e u) w.val‖ = r := by
  obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hw
  rw [synth_coeff X hX e u i,hu]
#print axioms refineWords
#print axioms refine_card
#print axioms groups_exist
#print axioms synth_coeff
#print axioms synth_zero
#print axioms synth_exact
#print axioms synth_positive
#print axioms synth_in
#print axioms synth_out
end
end QuditMainIntegration
