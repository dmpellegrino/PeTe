import Pair62
noncomputable section
namespace Helson
open MvPolynomial Finset
variable {n : ℕ}

theorem mask_homogeneous62 (S : Finset (Fin n)) (x : Fin n → ℂ)
    (a : Fin n →₀ ℕ) (c : ℂ) :
    (maskPoly61 S x (monomial a c)).IsHomogeneous (∑ j ∈ Sᶜ, a j) := by
  let b := fun j : Fin n => if j ∈ Sᶜ then a j else 0
  have e : (∑ j ∈ Sᶜ, a j) = ∑ j, b j := by
    unfold b
    rw [← Finset.sum_filter]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext j
    simp
  rw [e,maskPoly61,aeval_monomial,Finsupp.prod_fintype _ _ (by intro i; simp)]
  apply IsHomogeneous.C_mul
  apply IsHomogeneous.prod
  intro i _
  by_cases hi : i ∈ S
  · simp only [b,hi,if_true,mem_compl,not_true_eq_false,if_false]
    simpa using (isHomogeneous_C (Fin n) (x i)).pow (a i)
  · simp only [b,hi,if_false,mem_compl,not_false_eq_true,if_true]
    simpa using (isHomogeneous_X ℂ i).pow (a i)

theorem mask_monomial62 (S : Finset (Fin n)) (x y : Fin n → ℂ)
    (a : Fin n →₀ ℕ) (c : ℂ) :
    eval y (logMultiplier (maskPoly61 S x (monomial a c))) =
      (Real.log (1+∑ j ∈ Sᶜ, (a j : ℝ)) : ℂ) * eval (mask61 S x y) (monomial a c) := by
  rw [logMultiplier,symbol_homogeneous (mask_homogeneous62 S x a c),map_mul,eval_C,
    mask_eval61,Nat.cast_sum]
  rfl

#print axioms mask_monomial62
end Helson
