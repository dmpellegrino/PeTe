import Contract65
noncomputable section
namespace Helson
open MvPolynomial Finset
variable {n m : ℕ}
def polyIndex65 (P : MvPolynomial (Fin n) ℂ) :=
  P.support.image (fun a : Fin n →₀ ℕ => (a : Fin n → ℕ))
def polyCoeff65 (P : MvPolynomial (Fin n) ℂ) (a : Fin n → ℕ) :=
  coeff (Finsupp.equivFunOnFinite.symm a) P

theorem poly_sum65 (P : MvPolynomial (Fin n) ℂ) (f : (Fin n → ℕ) → ℂ → ℝ) :
    (∑ a ∈ polyIndex65 P, f a (polyCoeff65 P a)) =
      ∑ a ∈ P.support, f a (coeff a P) := by
  unfold polyIndex65 polyCoeff65
  rw [sum_image (by intro a _ b _ h; exact Finsupp.ext (congrFun h))]
  apply sum_congr rfl
  intro a _
  rw [show Finsupp.equivFunOnFinite.symm (a : Fin n → ℕ) = a from
    Finsupp.equivFunOnFinite.symm_apply_apply a]

theorem partial_inj65 (P : MvPolynomial (Fin n) ℂ) (j : Fin n) :
    Set.InjOn (fun a => a - Finsupp.single j 1)
      (↑(P.support.filter (fun a => a j ≠ 0)) : Set (Fin n →₀ ℕ)) := by
  intro a ha b hb e
  have ha' := (mem_filter.mp ha).2
  have hb' := (mem_filter.mp hb).2
  ext i
  have h := DFunLike.congr_fun e i
  by_cases hi : i = j
  · subst i
    simp at h
    omega
  simpa [Finsupp.single_apply,Ne.symm hi] using h

theorem deleted65 (w : ℝ) (a : Fin n →₀ ℕ) (j : Fin n) :
    d w (fun i => ((a - Finsupp.single j 1).erase j) i) = deleted w j a := by
  unfold d deleted
  rw [← mul_prod_erase univ _ (mem_univ j)]
  simp only [Finsupp.erase_same,show b w 0 = 1 by simp [b],one_mul]
  apply prod_congr rfl
  intro i hi
  have ne := (mem_erase.mp hi).1
  simp [Finsupp.erase_ne ne,Finsupp.single_apply,Ne.symm ne]
#print axioms poly_sum65
#print axioms partial_inj65
#print axioms deleted65
end Helson
