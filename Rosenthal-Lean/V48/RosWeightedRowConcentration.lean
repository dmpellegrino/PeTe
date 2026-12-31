import RosWeightedCopyReindex
open Finset
namespace RosWeighted
noncomputable section
variable {I X Q E : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
    [Nonempty X] [Fintype Q] [DecidableEq Q] [Nonempty Q] [SeminormedAddCommGroup E]

theorem row_concentration (v : I → X → Q → E) (w : I × X → ℝ)
    (hw : ∀ u, 0 ≤ w u) (hv : ∀ i a q, ‖v i a q‖ ≤ w (i,a))
    (hbudget : ∑ u, (w u)^2 ≤ (Fintype.card X:ℝ))
    (f : E → ℝ) (L r : ℝ) (hL : 0 < L) (hr : 0 < r)
    (hf : ∀ x y, |f x-f y| ≤ L*‖x-y‖) (s : X) :
    RosUnion.mass (univ.filter fun ω : RowSample I X Q =>
      r ≤ |rowAverage f (sampledRow v ω) -
        (∑ z : RowSample I X Q, f (sampledRow v z s))/(Fintype.card (RowSample I X Q):ℝ)|)
      ≤ 2*Real.exp (-(Fintype.card X:ℝ)*r^2/(32*L^2)) := by
  classical
  let e := copyToRow (I := I) (X := X) (Q := Q)
  have h := copy_concentration v w hw hv hbudget f L r hL hr
    (fun ω => rowAverage f (copyRow v ω)) rfl hf
  rw [copy_empirical_expectation v f s] at h
  have hm := (copyToRow (I := I) (X := X) (Q := Q)).sum_comp (fun ω => f (sampledRow v ω s))
  simp only [← copyRow_eq_sampledRow] at hm
  rw [hm] at h
  let A := univ.filter fun ω : RowSample I X Q =>
    r ≤ |rowAverage f (sampledRow v ω) -
      (∑ z : RowSample I X Q, f (sampledRow v z s))/(Fintype.card (RowSample I X Q):ℝ)|
  let B := univ.filter fun ω : CopySample I X Q =>
    r ≤ |rowAverage f (copyRow v ω) -
      (∑ z : RowSample I X Q, f (sampledRow v z s))/(Fintype.card (RowSample I X Q):ℝ)|
  have hmap : B.map e.toEmbedding = A := by
    ext z
    simp only [A,B,mem_map,mem_filter,mem_univ,true_and]
    constructor
    · rintro ⟨u,hu,rfl⟩
      exact hu
    · intro hz
      refine ⟨e.symm z,?_,e.apply_symm_apply z⟩
      have hh : copyRow v (e.symm z) = sampledRow v z := by
        funext s
        rw [copyRow_eq_sampledRow]
        exact congrArg (fun u => sampledRow v u s) (e.apply_symm_apply z)
      rw [hh]
      exact hz
  change RosUnion.mass A ≤ _
  rw [← hmap]
  unfold RosUnion.mass at h ⊢
  rw [card_map]
  exact h

#print axioms row_concentration
end
end RosWeighted
