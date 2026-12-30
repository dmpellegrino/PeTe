import SectionFive
import MarginalFormula
import SliceContinuous

noncomputable section
namespace Helson
open MeasureTheory MvPolynomial
open scoped Real

variable {n : ℕ} {p κ : ℝ}

def polynomialDensity (κ : ℝ) (P : MvPolynomial (Fin n) ℂ) (y : Fin n → ℂ) :=
  ‖eval y P‖^κ

def polynomialMarginal (p κ : ℝ) (P : MvPolynomial (Fin n) ℂ) :=
  coordDensity p (polynomialDensity κ P)

def radialEval (P : MvPolynomial (Fin n) ℂ) (s : ℝ) (y : Fin n → ℂ) :=
  eval (fun j => (Real.exp (-s) : ℂ) * y j) P

theorem radial_cont (P : MvPolynomial (Fin n) ℂ) (s : ℝ) : Continuous (radialEval P s) :=
  P.continuous_eval.comp (by fun_prop : Continuous
    (fun y : Fin n → ℂ => fun j => (Real.exp (-s) : ℂ) * y j))

theorem radial_integrable (hp : 1 < p) (hk : 1 < κ) (P : MvPolynomial (Fin n) ℂ) (s : ℝ) :
    Integrable (fun y => ‖radialEval P s y‖^κ) (bergmanLaw n p) := by
  letI := bergman_law_probability n hp
  have c : Continuous (fun y => ‖radialEval P s y‖^κ) :=
    (radial_cont P s).norm.rpow_const (fun _ => Or.inr (by linarith))
  obtain ⟨M,hM⟩ := joint_bdd hp c
  apply (integrable_const M).mono' c.aestronglyMeasurable
  filter_upwards [hM] with y hy
  rwa [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]

theorem polynomial_cont (hk : 1 < κ) (P : MvPolynomial (Fin n) ℂ) :
    Continuous (polynomialDensity κ P) :=
  P.continuous_eval.norm.rpow_const (fun _ => Or.inr (by linarith))

theorem polynomial_nonneg (κ : ℝ) (P : MvPolynomial (Fin n) ℂ) (y : Fin n → ℂ) :
    0 ≤ polynomialDensity κ P y := Real.rpow_nonneg (norm_nonneg _) _

theorem poly_marginal_cont (hp : 1 < p) (hk : 1 < κ) (P : MvPolynomial (Fin n) ℂ) (j : Fin n) :
    Continuous (polynomialMarginal p κ P j) :=
  slice_continuous hp _ (polynomial_cont hk P) j

theorem poly_marginal_nonneg (p κ : ℝ) (P : MvPolynomial (Fin n) ℂ) (j : Fin n) (z : ℂ) :
    0 ≤ polynomialMarginal p κ P j z := integral_nonneg fun _ => polynomial_nonneg κ P _

theorem poly_marginal_mass (hp : 1 < p) (hk : 1 < κ) (P : MvPolynomial (Fin n) ℂ)
    (hn : ∫ y, polynomialDensity κ P y ∂bergmanLaw n p = 1) (j : Fin n) :
    ∫ z, polynomialMarginal p κ P j z ∂bergman p = 1 :=
  marginal_mass (coord_marginal hp _ (polynomial_cont hk P) (polynomial_nonneg κ P) hn)
    (polynomial_cont hk P).measurable (polynomial_nonneg κ P) hn
    (fun i => (poly_marginal_cont hp hk P i).measurable) (poly_marginal_nonneg p κ P) j

def centeredAt (p : ℝ) (g : Fin n → ℂ → ℝ) (w : Fin n → ℂ) :=
  ∀ j (z : ℂ), ‖z‖ ≤ 1 → diskV p z * recentered p (g j) (w j) z ≤ recentered p (g j) (w j) 0

theorem poly_overlap (hp : 1 < p) (hk : 1 < κ) (P : MvPolynomial (Fin n) ℂ)
    (hn : ∫ y, polynomialDensity κ P y ∂bergmanLaw n p = 1) :
    let g := polynomialMarginal p κ P
    ∃ (w : Fin n → ℂ) (R : ℝ), (∀ j, ‖w j‖ < 1) ∧ centeredAt p g w ∧
      1 ≤ R ∧ scale (radii w) (diskK w) (1/R) = (Real.log R)^4 ∧
      Real.sqrt (cutoff R) * commonOverlap p (tensorDensity g) ≤ 80 * Real.exp (angularLoss p g w) := by
  have cg := poly_marginal_cont hp hk P
  have ng := poly_marginal_mass hp hk P hn
  obtain ⟨w,R,hw,hm,hr,eq⟩ := centers_and_rank hp cg ng
  exact ⟨w,R,hw,hm,hr,eq,common_overlap_bound hp _ (fun j => (cg j).measurable) ng
    (poly_marginal_nonneg p κ P) w hw le_rfl hr eq⟩
#print axioms radial_cont
#print axioms radial_integrable
#print axioms polynomial_cont
#print axioms polynomial_nonneg
#print axioms poly_marginal_cont
#print axioms poly_marginal_nonneg
#print axioms poly_marginal_mass
#print axioms poly_overlap
end Helson
