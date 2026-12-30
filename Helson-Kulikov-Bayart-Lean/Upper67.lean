import Assemble67
import Mean67
import Euler67
import Lower67
noncomputable section
namespace Helson
open MvPolynomial Real MeasureTheory AddCircle
attribute [local instance] Real.fact_zero_lt_one
variable {n m : ℕ} {P : MvPolynomial (Fin n) ℂ} {r : ℝ}

theorem flux_cont67 (P : MvPolynomial (Fin n) ℂ) (r ρ : ℝ) (hρ : 0 < ρ) (j : Fin n) :
    Continuous (flux67 P r ρ j) := by
  have h : Continuous (Function.uncurry (fun t x =>
      2*r * (radialNorm65 P j t x + ρ)^(r/2-1) * cross67 P j t x)) := by
    have hw := ((radial_cont67 P j).add (continuous_const (y := ρ))).rpow_const
      (p := r/2-1) (fun x => Or.inl (add_pos_of_nonneg_of_pos (sq_nonneg _) hρ).ne')
    exact (continuous_const.mul hw).mul (cross_cont67 P j)
  simpa only [Measure.restrict_univ] using
    continuous_parametric_integral_of_continuous (μ := torusLaw67 n) h isCompact_univ

theorem flux_zero67 (P : MvPolynomial (Fin n) ℂ) (r ρ : ℝ) (j : Fin n) :
    flux67 P r ρ j 0 = 0 := by
  simp [flux67,cross67,point67]

theorem upper_of_flux67 (hr : 1 ≤ r) (hu : r < 2) (hm0 : 0 < m) (hm : P.IsHomogeneous m)
    (df : ∀ ρ > 0, ∀ j, ∀ t ∈ Set.Ioo (0:ℝ) 1,
      HasDerivAt (flux67 P r ρ j) (energy (torusLaw67 n) r ρ (radialNorm65 P)
        (fun i => radialNorm65 (pderiv i P) i) j t) t) :
    (∑ j ∈ P.support, coeffMass64 (2/r-1) P j) ≤
      upperConstant64 * (haarMass64 r P)^(2/r) / (m:ℝ)^((2/r-1)/2) := by
  apply upper_of_large64 hr hu hm0 P hm
  exact large_radial67 hr hu hm0 hm (flux67 P r)
    (fun ρ hp j => (flux_cont67 P r ρ hp j).continuousOn)
    (fun ρ _ j => flux_zero67 P r ρ j)
    (fun ρ hp j t ht => mean67 P r ρ hp j t ht.1) df
    (fun ρ hp => euler67 hm r ρ hp)
#print axioms flux_cont67
#print axioms flux_zero67
#print axioms upper_of_flux67
end Helson
