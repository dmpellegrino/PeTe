import PolynomialData
import DualBound
import DualHolder
import RadialPair

noncomputable section
namespace Helson
open MeasureTheory MvPolynomial
open scoped Real

variable {n : ℕ} {p κ : ℝ}

def heatOverlap (p : ℝ) (q : (Fin n → ℂ) → ℝ) (s : ℝ) :=
  ∫ x, overlap (q ∘ Prod.fst) (exchangeEquiv n) x ∂paired (bergmanLaw n p) s

theorem radial_pair_sq (hp : 1 < p) (hk : 1 < κ) (hu : κ ≤ 2) (P : MvPolynomial (Fin n) ℂ)
    (hn : ∫ y, polynomialDensity κ P y ∂bergmanLaw n p = 1) {s : ℝ} (hs : 0 < s)
    (hm : (∫ y, ‖radialEval P s y‖^κ ∂bergmanLaw n p) ≤
      heatOverlap p (polynomialDensity κ P) s) :
    |radialPair p κ P s|^2 ≤ heatOverlap p (polynomialDensity κ P) s := by
  let q := polynomialDensity κ P
  let H := heatOverlap p q s
  letI := bergman_law_probability n hp
  have h1 : H ≤ 1 := by
    refine overlap_le_one (bergman_exchange hp hs) (q ∘ Prod.fst)
      (fun x => polynomial_nonneg κ P _) ?_
    exact (paired_integral _ hs q).trans hn
  have h0 : 0 ≤ ∫ y, ‖radialEval P s y‖^κ ∂bergmanLaw n p :=
    integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _
  have hκ : 0 < κ := by linarith
  have hl : (1:ℝ)/2 ≤ 1/κ := one_div_le_one_div_of_le hκ hu
  have hB : radialPair p κ P s ≤ Real.sqrt H := by
    rw [Real.sqrt_eq_rpow]
    exact (dual_holder hk (fun y => eval y P) (radialEval P s) P.continuous_eval.measurable
      (radial_cont P s).measurable hn (radial_integrable hp hk P s)).trans
      ((Real.rpow_le_rpow h0 hm (by positivity)).trans
        (Real.rpow_le_rpow_of_exponent_ge' (h0.trans hm) h1 (by norm_num) hl))
  rw [sq_abs]
  exact (pow_le_pow_left₀ (norm_nonneg _) hB 2).trans (Real.sq_sqrt (h0.trans hm)).le

/-- The two rotation estimates and the sum of escape probabilities.
The hypotheses separate the disk estimates from the radial Poisson inequality. -/
theorem polynomial_rotation_bounds (hp : 1 < p) (hk : 1 < κ) (hu : κ ≤ 2)
    (P : MvPolynomial (Fin n) ℂ)
    (hn : ∫ y, polynomialDensity κ P y ∂bergmanLaw n p = 1)
    (hd : 0 ≤ jointDeficit p (polynomialDensity κ P))
    (hrad : ∀ s ∈ Set.Ioc (0:ℝ) 1, (∫ y, ‖radialEval P s y‖^κ ∂bergmanLaw n p) ≤
      heatOverlap p (polynomialDensity κ P) s)
    {C : ℝ} (hc : 0 ≤ C)
    (hlocal : ∀ j (u : ℂ), ‖u‖ < 1 →
      let f := recentered p (polynomialMarginal p κ P j) u
      (∀ z : ℂ, ‖z‖ ≤ 1 → diskV p z * f z ≤ f 0) →
      Real.sqrt (f 0) ≤ (∫ z, Real.sqrt (f z) ∂bergman p) ∧ 1 - f 0 ≤ C * diskDeficit p f) :
    let g := polynomialMarginal p κ P
    let L := marginalLoss p g
    ∃ (w : Fin n → ℂ) (R : ℝ), (∀ j, ‖w j‖ < 1) ∧ centeredAt p g w ∧
      1 ≤ R ∧ scale (radii w) (diskK w) (1/R) = (Real.log R)^4 ∧
      (∑ j, ∫ z in escapeSet p (g j) (w j) 4, g j z ∂bergman p) ≤ (4*C)*L ∧
      Real.sqrt (cutoff R) * commonOverlap p (tensorDensity g) ≤ 80 * Real.exp (2*C*L) ∧
      (∫ s in (1/cutoff R)..1, radialPair p κ P s/s) ≤
        5*(4*(L+2*C*L+1)/((1/80)*(1/(20*π))))^(1/4 : ℝ) := by
  have cg := poly_marginal_cont hp hk P
  have ng := poly_marginal_mass hp hk P hn
  have hg := poly_marginal_nonneg p κ P
  obtain ⟨w,R,hw,hm,hr,eq⟩ := centers_and_rank hp cg ng
  have ht := fun j => hlocal j (w j) (hw j) (hm j)
  have ha := escape_and_angular hp (fun j => (cg j).measurable) ng hg w hw
    (fun j => (ht j).1) (fun j => (ht j).2)
  have cq := polynomial_cont hk P
  have hq := polynomial_nonneg κ P
  have marg := coord_marginal hp _ cq hq hn
  have result := overlap_and_correlation hp marg cq hq hn cg hg w hw hr eq
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hc) ha.1 (sub_le_self _ hd)
    (radialPair p κ P) (radialPair_meas hp κ P)
    (fun s hs => radial_pair_sq hp hk hu P hn hs.1 (hrad s hs))
  refine ⟨w,R,hw,hm,hr,eq,ha.2,result.1,?_⟩
  have hnonneg (s : ℝ) : |radialPair p κ P s| = radialPair p κ P s :=
    abs_of_nonneg (norm_nonneg _)
  simpa only [hnonneg] using result.2

#print axioms radial_pair_sq
#print axioms polynomial_rotation_bounds
end Helson
