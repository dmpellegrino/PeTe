import Path63
noncomputable section
namespace Helson
open MvPolynomial Set
variable {n : ℕ} {r : ℝ}

theorem pathTerm63 (hr : 1 ≤ r) (P : MvPolynomial (Fin n) ℂ) (a : Fin n →₀ ℕ) :
    ContinuousOn (fun z : ℝ × (Fin n → ℂ) =>
      (pathWeight63 r z.1 a : ℂ) * eval z.2 (monomial a (coeff a P)))
      (Ioi (1:ℝ) ×ˢ (univ : Set (Fin n → ℂ))) := by
  intro z hz
  have h := (pathWeight63_deriv hr (show 1 < z.1 from hz.1) a).ofReal_comp.continuousAt
  exact ((h.comp (x := z) continuous_fst.continuousAt).mul
    (((monomial a (coeff a P)).continuous_eval.comp continuous_snd).continuousAt)).continuousWithinAt

theorem pathCont63 (hr : 1 ≤ r) (P : MvPolynomial (Fin n) ℂ) :
    ContinuousOn (fun z : ℝ × (Fin n → ℂ) => eval z.2 (path63 r P z.1))
      (Ioi (1:ℝ) ×ˢ (univ : Set (Fin n → ℂ))) := by
  simp_rw [path63,multi_eval62]
  exact continuousOn_finset_sum _ fun a _ => pathTerm63 hr P a

theorem weightedCont63 (hr : 1 ≤ r) (P : MvPolynomial (Fin n) ℂ) :
    ContinuousOn (fun z : ℝ × (Fin n → ℂ) => eval z.2 (weightedOp62 z.1 (path63 r P z.1)))
      (Ioi (1:ℝ) ×ˢ (univ : Set (Fin n → ℂ))) := by
  simp_rw [weightedOp62,multi_eval62,path63_support]
  apply continuousOn_finset_sum
  intro a _
  have e (z : ℝ × (Fin n → ℂ)) :
      eval z.2 (monomial a (coeff a (path63 r P z.1))) =
        (pathWeight63 r z.1 a : ℂ) * eval z.2 (monomial a (coeff a P)) := by
    rw [path63_coeff,eval_monomial,eval_monomial,mul_assoc]
    rfl
  simp_rw [e]
  exact (Complex.continuous_ofReal.comp ((ell_cont63 a).comp continuous_fst)).continuousOn.mul
    (pathTerm63 hr P a)

#print axioms pathCont63
#print axioms weightedCont63
end Helson
