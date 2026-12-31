import RosWeightedRowLaw
open Finset
namespace RosWeighted
noncomputable section
variable {I X Q K : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
    [Nonempty X] [Fintype Q] [DecidableEq Q] [Nonempty Q] [Field K] [CharZero K]

theorem rowDraw_mean (s : X) (f : (I → X × Q) → K) :
    (∑ ω : RowSample I X Q, f (rowDraw s ω))/(Fintype.card (RowSample I X Q):K) =
      (∑ a : I → X × Q, f a)/(Fintype.card (I → X × Q):K) := by
  classical
  let a₀ : I → X × Q := fun _ => Classical.choice inferInstance
  let c := (univ.filter fun ω : RowSample I X Q => rowDraw s ω = a₀).card
  have hc (a : I → X × Q) : (univ.filter fun ω : RowSample I X Q => rowDraw s ω = a).card = c :=
    rowDraw_fiber_card s a a₀
  have hcount : Fintype.card (RowSample I X Q) = Fintype.card (I → X × Q)*c := by
    have h := sum_fiberwise (univ : Finset (RowSample I X Q)) (rowDraw s) (fun _ => (1:ℕ))
    simp only [sum_const,nsmul_eq_mul,mul_one,card_univ,hc] at h
    simpa [nsmul_eq_mul] using h.symm
  have hsum : (∑ ω : RowSample I X Q, f (rowDraw s ω)) = (c:K)*(∑ a, f a) := by
    have h := sum_fiberwise_eq_sum_filter' (univ : Finset (RowSample I X Q))
      (univ : Finset (I → X × Q)) (rowDraw s) f
    simp only [mem_univ,sum_const,nsmul_eq_mul,hc] at h
    rw [mul_sum]
    simpa using h.symm
  have hc0 : (c:K) ≠ 0 := by
    obtain ⟨ω,hω⟩ := rowDraw_surjective s a₀
    have hpos : 0 < c := card_pos.mpr ⟨ω,mem_filter.mpr ⟨mem_univ _,hω⟩⟩
    exact Nat.cast_ne_zero.mpr hpos.ne'
  rw [hsum,hcount,Nat.cast_mul,mul_comm (Fintype.card (I → X × Q):K)]
  exact mul_div_mul_left _ _ hc0

theorem rowDraw_product (s : X) (f : I → X × Q → K) :
    (∑ ω : RowSample I X Q, ∏ i, f i (rowDraw s ω i))/(Fintype.card (RowSample I X Q):K) =
      ∏ i, (∑ a : X × Q, f i a)/(Fintype.card (X × Q):K) := by
  classical
  rw [rowDraw_mean s (fun a : I → X × Q => ∏ i, f i (a i))]
  have h := prod_univ_sum (fun _ : I => (univ : Finset (X × Q))) f
  rw [Fintype.piFinset_univ] at h
  rw [← h,Fintype.card_pi,Nat.cast_prod,prod_div_distrib]

#print axioms rowDraw_mean
#print axioms rowDraw_product
end
end RosWeighted
