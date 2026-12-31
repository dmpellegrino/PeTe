import RosWeightedRowProduct
open Finset
namespace RosWeighted
noncomputable section
variable {I X Q K : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
    [Nonempty X] [Fintype Q] [DecidableEq Q] [Nonempty Q] [Field K] [CharZero K]

theorem rowDraw_marginal (s : X) (i : I) (g : X × Q → K) :
    (∑ ω : RowSample I X Q, g (rowDraw s ω i))/(Fintype.card (RowSample I X Q):K) =
      (∑ a : X × Q, g a)/(Fintype.card (X × Q):K) := by
  classical
  let f : I → X × Q → K := fun j a => if j=i then g a else 1
  have hc : (Fintype.card (X × Q):K) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have h := rowDraw_product s f
  have h1 (ω : RowSample I X Q) : (∏ j, f j (rowDraw s ω j)) = g (rowDraw s ω i) := by
    rw [prod_eq_single i]
    · simp [f]
    · intro j hj hji; simp [f,hji]
    · simp
  have h2 : (∏ j, (∑ a : X × Q, f j a)/(Fintype.card (X × Q):K)) =
      (∑ a : X × Q, g a)/(Fintype.card (X × Q):K) := by
    rw [prod_eq_single i]
    · simp [f]
    · intro j hj hji
      simp [f,hji,nsmul_eq_mul,hc]
    · simp
  simpa only [h1,h2] using h

theorem rowDraw_norm_moment {E : Type} [Norm E] (v : I → X → Q → E) (w : I → X → ℝ)
    (h : ∀ i x q, ‖v i x q‖ = w i x) (p : ℝ) (s : X) (i : I) :
    (∑ ω : RowSample I X Q, ‖rowTerm v ω s i‖^p)/(Fintype.card (RowSample I X Q):ℝ) =
      (∑ x, (w i x)^p)/(Fintype.card X:ℝ) := by
  simp only [rowTerm,h]
  exact column_expectation (Q := Q) (fun x => (w i x)^p) i s

#print axioms rowDraw_marginal
#print axioms rowDraw_norm_moment
end
end RosWeighted
