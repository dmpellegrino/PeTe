import MazurPoint
noncomputable section
namespace Helson
open MeasureTheory MvPolynomial
variable {n : ℕ} {p κ s : ℝ}

def dualCross (κ : ℝ) (P : MvPolynomial (Fin n) ℂ) (x : PairSpace n) :=
  powerDual κ (eval x.1 P) * eval (spin x.2 x.1) P

theorem dual_cross (hp : 1 < p) (hk : 1 < κ) (hs : 0 < s)
    (P : MvPolynomial (Fin n) ℂ) :
    Integrable (dualCross κ P) (paired (bergmanLaw n p) s) ∧
    (∫ x, dualCross κ P x ∂paired (bergmanLaw n p) s) = poissonPair p κ P s := by
  letI := angle_law_probability n hs
  letI := bergman_law_probability n hp
  have hi := avg_pair_integrable hp hs
    (P.continuous_eval.norm.rpow_const (fun _ => Or.inr (sub_nonneg.mpr hk.le)))
    P.continuous_eval.norm
  have cs : Continuous (fun x : PairSpace n => spin x.2 x.1) := by unfold spin; fun_prop
  have h : Integrable (dualCross κ P) (paired (bergmanLaw n p) s) := by
    apply hi.mono'
    · exact (((dual_bdd hp hk P.continuous_eval).1.comp measurable_fst).mul
        (P.continuous_eval.comp cs).measurable).aestronglyMeasurable
    filter_upwards with x
    rw [dualCross,norm_mul,powerDual_norm hk]
  refine ⟨h,?_⟩
  rw [paired,integral_prod _ h]
  simp only [dualCross,integral_const_mul,poissonPair,powerDual]

def dualDrop (κ : ℝ) (P : MvPolynomial (Fin n) ℂ) (x : PairSpace n) :=
  polynomialDensity κ P x.1 - (dualCross κ P x).re

theorem dual_drop (hp : 1 < p) (hk : 1 < κ) (hs : 0 < s)
    (P : MvPolynomial (Fin n) ℂ) (hn : ∫ y, polynomialDensity κ P y ∂bergmanLaw n p = 1) :
    Integrable (dualDrop κ P) (paired (bergmanLaw n p) s) ∧
    (∫ x, dualDrop κ P x ∂paired (bergmanLaw n p) s) = 1-(poissonPair p κ P s).re := by
  letI := bergman_law_probability n hp
  obtain ⟨hi,he⟩ := dual_cross hp hk hs P
  have hq := joint_cont_integrable hp (polynomial_cont hk P)
  have h := ((paired_fst (bergmanLaw n p) hs).integrable_comp hq.aestronglyMeasurable).mpr hq
  change Integrable (fun x : PairSpace n => polynomialDensity κ P x.1)
    (paired (bergmanLaw n p) s) at h
  refine ⟨h.sub hi.re,?_⟩
  unfold dualDrop
  have hir : Integrable (fun x => (dualCross κ P x).re) (paired (bergmanLaw n p) s) := hi.re
  rw [integral_sub h hir,paired_integral _ hs (polynomialDensity κ P),hn,← he]
  exact congrArg (fun r : ℝ => 1-r) (integral_re hi)

theorem dual_symm (hk : 1 < κ) (P : MvPolynomial (Fin n) ℂ) (x : PairSpace n) :
    dualDrop κ P x + dualDrop κ P (exchangeEquiv n x) =
      ((powerDual κ (eval x.1 P) - powerDual κ (eval (spin x.2 x.1) P)) *
        (eval x.1 P - eval (spin x.2 x.1) P)).re := by
  change dualDrop κ P x + dualDrop κ P (spin x.2 x.1,-x.2) = _
  simp only [dualDrop,dualCross,polynomialDensity,spin_cancel,sub_mul,mul_sub,
    Complex.sub_re,powerDual_self hk]
  ring

#print axioms dual_cross
#print axioms dual_drop
#print axioms dual_symm
end Helson
