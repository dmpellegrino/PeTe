import RosWeightedCopyRows
open Finset
namespace RosWeighted
noncomputable section
variable {I X Q E : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
    [Nonempty X] [DecidableEq Q] [SeminormedAddCommGroup E]

theorem copySwap_row_change (rank : I × X → ℕ) (n : ℕ) (i : I) (a : X)
    (hr : rank (i,a) = n) (x y z : CopySample I X Q)
    (hxy : copyLabel rank n x = copyLabel rank n y)
    (hz : copyLabel rank (n+1) z = copyLabel rank (n+1) x)
    (v : I → X → Q → E) (A : ℝ) (hA : 0 ≤ A)
    (hv : ∀ b q, n ≤ rank (i,b) → ‖v i b q‖ ≤ A)
    (f : E → ℝ) (L : ℝ) (hL : 0 ≤ L) (hf : ∀ x y, |f x-f y| ≤ L*‖x-y‖) :
    |rowAverage f (copyRow v z) -
      rowAverage f (copyRow v (copySwap i a (x.1 i a) (y.1 i a) (x.2 (i,a)) (y.2 (i,a)) z))|
      ≤ 4*A*L/(Fintype.card X:ℝ) := by
  classical
  let s := x.1 i a
  let t := y.1 i a
  let w := copySwap i a s t (x.2 (i,a)) (y.2 (i,a)) z
  let base := fun r => ∑ j ∈ univ.erase i, copyContribution v z j r
  have hbase (r : X) : (∑ j ∈ univ.erase i, copyContribution v w j r) = base r := by
    apply sum_congr rfl
    intro j hj
    exact copySwap_other v z i j a s t r _ _ (mem_erase.mp hj).1
  have hs : z.1 i a = s := ((copyLabel_eq_iff rank (n+1) z x).mp hz (i,a) (by omega)).1
  have hinvs : (z.1 i).symm s = a := by rw [← hs,Equiv.symm_apply_apply]
  have hinvt : n ≤ rank (i,(z.1 i).symm t) := copySwap_displaced_rank rank n i a hr x y z hxy hz
  have hrow1 : copyRow v z = fun r => base r + copyContribution v z i r := by
    funext r; exact copyRow_split v z i r
  have hrow2 : copyRow v w = fun r => base r + copyContribution v w i r := by
    funext r; rw [copyRow_split v w i r,hbase]
  change |rowAverage f (copyRow v z) - rowAverage f (copyRow v w)| ≤ _
  rw [hrow1,hrow2]
  apply two_row_replacement_bound f L A hL hA hf base _ _ s t
  · intro r hrs hrt
    exact (copySwap_outside v z i a s t r _ _ hs hrs hrt).symm
  · unfold copyContribution
    apply hv
    rw [hinvs,hr]
  · unfold copyContribution
    apply hv
    change n ≤ rank (i,((copySwap i a s t _ _ z).1 i).symm s)
    rw [copySwap_inverse_position,Equiv.swap_apply_left]
    exact hinvt
  · exact hv _ _ hinvt
  · unfold copyContribution
    apply hv
    change n ≤ rank (i,((copySwap i a s t _ _ z).1 i).symm t)
    rw [copySwap_inverse_position,Equiv.swap_apply_right,hinvs,hr]

#print axioms copySwap_row_change
end
end RosWeighted
