import MeanSymbol62
import Monomial62
import Symbol62
noncomputable section
namespace Helson
open MeasureTheory Real MvPolynomial
variable {n : ℕ} {p κ : ℝ}

theorem mask_symbol62 (S : Finset (Fin n)) (x y : Fin n → ℂ)
    (P : MvPolynomial (Fin n) ℂ) :
    eval y (logMultiplier (maskPoly61 S x P)) =
      eval (mask61 S x y) (multiSymbol62 (restrictedWeight62 Sᶜ) P) := by
  rw [multi_eval62]
  rw [congrArg (maskPoly61 S x) P.as_sum]
  unfold maskPoly61
  rw [map_sum,log_sum62,map_sum]
  exact Finset.sum_congr rfl fun a _ => mask_monomial62 S x y a (coeff a P)

set_option maxHeartbeats 800000 in
theorem section_symbol62 (hp : 1 < p) (hk : 1 < κ) (P : MvPolynomial (Fin n) ℂ)
    (S : Finset (Fin n)) :
    (∫ x, sectionPair61 p κ P S x ∂bergmanLaw n p) =
      ∑ a ∈ P.support, restrictedWeight62 Sᶜ a * dualCoeff p κ P a := by
  letI := bergman_law_probability n hp
  let μ := bergmanLaw n p
  let Q := multiSymbol62 (restrictedWeight62 Sᶜ) P
  let F := fun y => powerDual κ (eval y P) * eval y Q
  have hi : Integrable F μ := dual_eval_integrable hp hk P.continuous_eval Q.continuous_eval
  have ht := mask61_preserving hp S
  have e := integral_map ht.measurable.aemeasurable
    (show AEStronglyMeasurable F (Measure.map (mask61 S).uncurry (μ.prod μ)) by
      unfold μ; rw [ht.map_eq]; exact hi.aestronglyMeasurable)
  unfold μ at e
  rw [ht.map_eq] at e
  have hj := pair_product62 hp hk P S
  rw [← multi_pair62 hp hk P (restrictedWeight62 Sᶜ)]
  change _ = (∫ y, F y ∂bergmanLaw n p).re
  rw [e]
  unfold sectionPair61 logPair
  refine (integral_re hj.integral_prod_left).trans ?_
  refine (congrArg Complex.re (integral_prod _ hj).symm).trans ?_
  apply congrArg Complex.re
  apply integral_congr_ae
  filter_upwards with u
  simp only [mask_symbol62,mask_eval61,F,Q,Function.uncurry,mask61]
  rfl

def weightedOp62 (p : ℝ) (P : MvPolynomial (Fin n) ℂ) :=
  multiSymbol62 (fun a => ell (sampleRate p) (fun j => a j)) P

theorem weighted_identity62 (hp : 1 < p) (hk : 1 < κ) (P : MvPolynomial (Fin n) ℂ) :
    (∫ y, powerDual κ (eval y P) * eval y (weightedOp62 p P) ∂bergmanLaw n p).re =
      chooseAvg (sampleRate p) (List.finRange n)
        (fun U => ∫ x, sectionPair61 p κ P Uᶜ x ∂bergmanLaw n p) := by
  unfold weightedOp62
  rw [multi_pair62 hp hk]
  simp_rw [section_symbol62 hp hk P,compl_compl]
  rw [choose_sum62 _ _ P.support restrictedWeight62 (dualCoeff p κ P)]
  exact Finset.sum_congr rfl fun a _ => congrArg (· * dualCoeff p κ P a)
    (mean_symbol62 (sampleRate p) a).symm

#print axioms weighted_identity62
end Helson
