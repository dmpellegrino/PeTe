import BareCompare65
import BareDeriv65
import BareLimit65
noncomputable section
namespace Helson
open MeasureTheory Real MvPolynomial Filter Topology Set
variable {n : ℕ} {r a : ℝ}

theorem bare_endpoint65 (hr : 1 ≤ r) (ha : 1 < a) (he : r*a = 2)
    (P : MvPolynomial (Fin n) ℂ) (hP : P ≠ 0) :
    bareMass65 r P a ≤ (haarMass64 r P)^(2/r) := by
  have hl := bare_limit65 hr P
  have hr0 : 0 < r := by linarith
  have ht : Tendsto (fun b : ℝ => 2/(r*b)) (𝓝[>] 1) (𝓝 (2/r)) := by
    simpa using (tendsto_const_nhds (x := (2:ℝ))).div
      (tendsto_const_nhds.mul (tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto id (𝓝[>] (1:ℝ)) (𝓝 1)))
      (by positivity : r*(1:ℝ) ≠ 0)
  apply le_of_tendsto_of_tendsto tendsto_const_nhds
    (hl.rpow ht (Or.inr (by positivity)))
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ha)] with b hb h
  exact bare_compare65 hr hb (le_of_lt h) he P hP (fun _ hp => bare_deriv65 hr hp P)

theorem contract65 (hr : 1 ≤ r) (hu : r < 2) (P : MvPolynomial (Fin n) ℂ) :
    ∑ a ∈ P.support, coeffMass64 (2/r-1) P a ≤ (haarMass64 r P)^(2/r) := by
  have hr0 := zero_lt_one.trans_le hr
  have ha : 1 < 2/r := (one_lt_div hr0).mpr hu
  have he : r*(2/r) = 2 := mul_div_cancel₀ _ hr0.ne'
  by_cases hP : P = 0
  · have ht : 0 ≤ haarMass64 r P := by
      rw [← haar_mass64 hr]
      exact integral_nonneg (polynomial_nonneg r P)
    rw [show ∑ a ∈ P.support, coeffMass64 (2/r-1) P a = 0 by simp [hP]]
    positivity
  refine le_trans (le_of_eq ?_) (bare_endpoint65 hr ha he P hP)
  unfold bareMass65 polynomialDensity
  rw [he]
  simp_rw [Real.rpow_two]
  rw [orthogonal64 ha P]
  simp_rw [moment64 ha, coeffMass64, d, Finset.prod_inv_distrib, div_eq_mul_inv]
#print axioms bare_endpoint65
#print axioms contract65
end Helson
