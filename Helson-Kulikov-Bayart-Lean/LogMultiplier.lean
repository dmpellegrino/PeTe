import DegreeSymbol
import LogKernel
noncomputable section
namespace Helson
open MeasureTheory MvPolynomial Set
variable {n m : ℕ} {p κ : ℝ}

def logPair (p κ : ℝ) (P : MvPolynomial (Fin n) ℂ) :=
  (∫ y, powerDual κ (eval y P) * eval y (logMultiplier P) ∂bergmanLaw n p).re

def logIntegrand (p κ : ℝ) (P : MvPolynomial (Fin n) ℂ) (s : ℝ) :=
  Real.exp (-s) * (1-(poissonPair p κ P s).re) / s

theorem self_pair (hp : 1 < p) (hk : 1 < κ) (P : MvPolynomial (Fin n) ℂ)
    (hn : ∫ y, polynomialDensity κ P y ∂bergmanLaw n p = 1) :
    (∫ y, powerDual κ (eval y P) * eval y P ∂bergmanLaw n p).re = 1 := by
  have e : (∫ y, (powerDual κ (eval y P) * eval y P).re ∂bergmanLaw n p) = 1 := by
    simp_rw [powerDual_self hk]
    exact hn
  exact (integral_re (dual_eval_integrable hp hk P.continuous_eval P.continuous_eval)).symm.trans e

theorem dualCoeff_sum (hp : 1 < p) (hk : 1 < κ) (P : MvPolynomial (Fin n) ℂ)
    (hn : ∫ y, polynomialDensity κ P y ∂bergmanLaw n p = 1) :
    ∑ a ∈ P.support, dualCoeff p κ P a = 1 := by
  have he : degreeSymbol (fun _ => 1) P = P := by
    simpa only [degreeSymbol,Complex.ofReal_one,one_mul] using P.as_sum.symm
  have e := symbol_pair hp hk P (fun _ => 1)
  rw [he,self_pair hp hk P hn] at e
  simpa using e.symm

theorem log_expansion (hp : 1 < p) (hk : 1 < κ) (P : MvPolynomial (Fin n) ℂ)
    (hn : ∫ y, polynomialDensity κ P y ∂bergmanLaw n p = 1) {s : ℝ} (hs : 0 < s) :
    logIntegrand p κ P s =
      ∑ a ∈ P.support, logKernel a.degree s * dualCoeff p κ P a := by
  have he : (poissonPair p κ P s).re =
      ∑ a ∈ P.support, Real.exp (a.degree*(-s)) * dualCoeff p κ P a := by
    rw [← symbol_pair hp hk P (fun k => Real.exp (k*(-s)))]
    unfold poissonPair
    simp_rw [poisson_polynomial hs,symbol_radial]
    rfl
  unfold logIntegrand
  rw [he,← dualCoeff_sum hp hk P hn,← Finset.sum_sub_distrib,Finset.mul_sum,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro a _
  unfold logKernel
  ring

theorem log_representation (hp : 1 < p) (hk : 1 < κ) (P : MvPolynomial (Fin n) ℂ)
    (hn : ∫ y, polynomialDensity κ P y ∂bergmanLaw n p = 1) :
    IntegrableOn (logIntegrand p κ P) (Ioi 0) ∧
      logPair p κ P = ∫ s in Ioi (0:ℝ), logIntegrand p κ P s := by
  let F := fun (a : Fin n →₀ ℕ) s => logKernel a.degree s * dualCoeff p κ P a
  have hi (a) (_ : a ∈ P.support) : IntegrableOn (F a) (Ioi 0) :=
    (log_kernel (Nat.cast_nonneg a.degree)).1.mul_const _
  have e : logIntegrand p κ P =ᵐ[volume.restrict (Ioi 0)] fun s => ∑ a ∈ P.support, F a s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact log_expansion hp hk P hn hs
  refine ⟨(integrable_finset_sum _ hi).congr e.symm,?_⟩
  rw [integral_congr_ae e,integral_finset_sum _ hi,logPair,logMultiplier,symbol_pair hp hk]
  apply Finset.sum_congr rfl
  intro a _
  unfold F
  rw [integral_mul_const,(log_kernel (Nat.cast_nonneg a.degree)).2]

theorem homogeneous_log_pair (hp : 1 < p) (hk : 1 < κ) (P : MvPolynomial (Fin n) ℂ)
    (hm : P.IsHomogeneous m) (hn : ∫ y, polynomialDensity κ P y ∂bergmanLaw n p = 1) :
    logPair p κ P = Real.log (1+m) := by
  rw [logPair,logMultiplier,symbol_homogeneous hm]
  simp_rw [map_mul,eval_C,mul_left_comm (powerDual _ _) _ (eval _ P)]
  rw [integral_const_mul,Complex.re_ofReal_mul,self_pair hp hk P hn,mul_one]

#print axioms log_representation
#print axioms homogeneous_log_pair
end Helson
