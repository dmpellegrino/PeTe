import Bare65
noncomputable section
namespace Helson
open MvPolynomial Finset
variable {n m : ℕ} {P : MvPolynomial (Fin n) ℂ}

def slicePoly65 (P : MvPolynomial (Fin n) ℂ) (j : Fin n) (t : ℂ) :=
  ∑ a ∈ P.support, monomial (a.erase j) (coeff a P * t^(a j))

theorem slice_eval65 (P : MvPolynomial (Fin n) ℂ) (j : Fin n) (t : ℂ) (y : Fin n → ℂ) :
    eval y (slicePoly65 P j t) = eval (Function.update y j t) P := by
  rw [congrArg (eval (Function.update y j t)) P.as_sum]
  rw [slicePoly65,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [eval_monomial,eval_monomial,mul_assoc]
  congr 1
  let v := Function.update y j t
  have e : (a.erase j).prod (fun i k => v i ^ k) = (a.erase j).prod (fun i k => y i ^ k) := by
    apply Finsupp.prod_congr
    intro i hi
    have hij : i ≠ j := by
      intro h
      subst i
      simp at hi
    rw [show v i = y i from Function.update_of_ne hij _ _]
  have h := congrArg (fun b : Fin n →₀ ℕ => b.prod (fun i k => v i ^ k))
    (Finsupp.single_add_erase j a)
  dsimp only at h
  rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
    Finsupp.prod_single_index (h := fun i (k : ℕ) => v i ^ k) (pow_zero _),e,show v j = t by simp [v]] at h
  exact h

theorem slice_inj65 (hm : P.IsHomogeneous m) (j : Fin n) :
    Set.InjOn (fun a : Fin n →₀ ℕ => a.erase j) (P.support : Set (Fin n →₀ ℕ)) := by
  have hd (a : Fin n →₀ ℕ) (ha : a ∈ P.support) : a j + (a.erase j).degree = m := by
    have h : a.degree = m := by
      by_contra hne
      exact (MvPolynomial.mem_support_iff.mp ha) (hm.coeff_eq_zero hne)
    have e := congrArg Finsupp.degree (Finsupp.single_add_erase j a)
    rw [Finsupp.degree_add,Finsupp.degree_single,h] at e
    exact e
  intro a ha b hb e
  change a.erase j = b.erase j at e
  have h := hd a ha
  rw [e,← hd b hb] at h
  have hj := Nat.add_right_cancel h
  exact (Finsupp.single_add_erase j a).symm.trans
    (by rw [hj,e,Finsupp.single_add_erase])

theorem slice_coeff65 (hm : P.IsHomogeneous m) (j : Fin n) (t : ℂ)
    {a : Fin n →₀ ℕ} (ha : a ∈ P.support) :
    coeff (a.erase j) (slicePoly65 P j t) = coeff a P * t^(a j) := by
  rw [slicePoly65,coeff_sum,Finset.sum_eq_single_of_mem a ha]
  · simp
  intro b hb hne
  rw [coeff_monomial,if_neg (fun e => hne (slice_inj65 hm j hb ha e))]

theorem slice_weighted65 (hm : P.IsHomogeneous m) (j : Fin n) (t : ℂ) (w : ℝ) :
    (∑ a ∈ (slicePoly65 P j t).support, coeffMass64 w (slicePoly65 P j t) a) =
      ∑ a ∈ P.support, ‖coeff a P‖^2 * (‖t‖^2)^(a j) / d w (fun i => (a.erase j) i) := by
  have sub : (slicePoly65 P j t).support ⊆ P.support.image (fun a => a.erase j) := by
    intro a ha
    by_contra h
    apply (MvPolynomial.mem_support_iff.mp ha)
    rw [slicePoly65,coeff_sum]
    apply Finset.sum_eq_zero
    intro b hb
    rw [coeff_monomial,if_neg (fun e => h (Finset.mem_image.mpr ⟨b,hb,e⟩))]
  rw [Finset.sum_subset sub,Finset.sum_image (slice_inj65 hm j)]
  · apply Finset.sum_congr rfl
    intro a ha
    rw [coeffMass64,slice_coeff65 hm j t ha,norm_mul,mul_pow,norm_pow,← pow_mul,← pow_mul,mul_comm (a j)]
  · intro a _ h
    rw [coeffMass64,MvPolynomial.not_mem_support_iff.mp h,norm_zero]
    norm_num

theorem slice_parseval65 (hm : P.IsHomogeneous m) (j : Fin n) (t : ℂ) :
    haarMass64 2 (slicePoly65 P j t) =
      ∑ a ∈ P.support, ‖coeff a P‖^2 * (‖t‖^2)^(a j) := by
  rw [parseval64]
  simpa [coeffMass64,d,b] using slice_weighted65 hm j t 0

#print axioms slice_eval65
#print axioms slice_weighted65
#print axioms slice_parseval65
end Helson
