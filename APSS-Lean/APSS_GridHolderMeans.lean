import APSS_GridSummation

open MeasureTheory ProbabilityTheory GaussianMeasure
open scoped BigOperators NNReal ENNReal
namespace APSS
noncomputable section
set_option maxHeartbeats 1500000

/-- Sorting moduli does not change a finite power sum. -/
theorem gridMagnitude_power_sum {d : ℕ} (w : Fin d → ℝ) (s : ℝ) :
    (∑ i : Fin d, (gridMagnitude w i.val)^s) = ∑ i, |w i|^s := by
  simp_rw [gridMagnitude, dif_pos (Fin.isLt _)]
  exact Equiv.sum_comp (gridSort w) (fun i => |w i|^s)

/-- On the power unit ball, increasing the exponent can only decrease the power sum. -/
theorem gridLP_unit_mono {d : ℕ} (w : Fin d → ℝ) {p q : ℝ}
    (hp : 0 < p) (hpq : p ≤ q) (hw : ∑ i, |w i|^p ≤ 1) :
    ∑ i, |w i|^q ≤ 1 := by
  have h1 (i : Fin d) : |w i| ≤ 1 := by
    by_contra! h
    have H := Real.rpow_lt_rpow (by norm_num : 0 ≤ (1:ℝ)) h hp
    rw [Real.one_rpow] at H
    have hh := Finset.single_le_sum (f := fun j => |w j|^p)
      (fun j _ => Real.rpow_nonneg (abs_nonneg _) _) (Finset.mem_univ i)
    linarith
  refine (Finset.sum_le_sum (fun i _ => ?_)).trans hw
  rcases eq_or_lt_of_le (abs_nonneg (w i)) with h | h
  · rw [← h,Real.zero_rpow (by linarith : q ≠ 0),Real.zero_rpow hp.ne']
  · exact Real.rpow_le_rpow_of_exponent_ge h (h1 i) hpq

/-- Hölder for paired decreasing rearrangements, in the exact expression
occurring after Abel summation. -/
theorem gridSortedHolder {d : ℕ} (w z : Fin d → ℝ) {q v : ℝ}
    (hqv : q.HolderConjugate v) :
    (∑ j ∈ Finset.range d, gridMagnitude w j*gridMagnitude z j) ≤
      (∑ i, |w i|^v)^(1/v)*(∑ i, |z i|^q)^(1/q) := by
  rw [← Fin.sum_univ_eq_sum_range (fun j => gridMagnitude w j*gridMagnitude z j) d]
  have H := Real.inner_le_Lp_mul_Lq_of_nonneg Finset.univ
    (f := fun i : Fin d => gridMagnitude w i.val)
    (g := fun i : Fin d => gridMagnitude z i.val) hqv.symm
    (fun i _ => gridMagnitude_nonneg _ _) (fun i _ => gridMagnitude_nonneg _ _)
  rw [gridMagnitude_power_sum,gridMagnitude_power_sum] at H
  exact H

/-- The sorted scalar product is bounded by the output norm when the test
vector is in the conjugate-exponent unit ball. -/
theorem gridSortedHolder_unit {d : ℕ} (w z : Fin d → ℝ) {q v : ℝ}
    (hqv : q.HolderConjugate v) (hw : ∑ i, |w i|^v ≤ 1) :
    (∑ j ∈ Finset.range d, gridMagnitude w j*gridMagnitude z j) ≤
      (∑ i, |z i|^q)^(1/q) := by
  refine (gridSortedHolder w z hqv).trans ?_
  have H : (∑ i, |w i|^v)^(1/v) ≤ 1 := by
    exact lpBound_root hqv.symm.pos zero_le_one (by simpa [lpBound] using hw)
  exact mul_le_of_le_one_left (by positivity) H

/-- Integrability of the precise Abel-summed expression follows from the
integrability of the finitely many top-sum functionals. -/
theorem gridSortedPair_integrable {d m n : ℕ} (A : Fin m → Fin n → ℝ)
    (e : Fin m × Fin n → Fin d) (he : Function.Injective e) (x : Fin n → ℝ) (y : Fin m → ℝ) :
    Integrable (fun z => ∑ j ∈ Finset.range m, gridMagnitude y j * gridMagnitude (gridMatrixVector A e x z) j)
      (stdGaussianE d) := by
  have H : Integrable (fun z => ∑ r ∈ Finset.range m, gridDelta y r*gridTopSum (r+1) (gridMatrixVector A e x z)) (stdGaussianE d) := by
    exact integrable_finsetSum _ (fun r _ => (gridGaussianTop_integrable (r+1) A e he x).const_mul (gridDelta y r))
  exact H.congr (Filter.Eventually.of_forall fun z => gridWeightedTop_eq y (gridMatrixVector A e x z))

/-- The complete expectation contribution. This applies unchanged to the
transposed matrix on the same Gaussian coordinates. -/
theorem gridWeightedTop_mean_bound {d m n : ℕ} (A : Fin m → Fin n → ℝ)
    (e : Fin m × Fin n → Fin d) (he : Function.Injective e) (x : Fin n → ℝ) (y : Fin m → ℝ)
    {q v D : ℝ} (hqv : q.HolderConjugate v) (hD : 0 ≤ D)
    (hy : ∑ i, |y i|^v ≤ 1) (hrow : ∑ i, (rowSquare A x i)^q ≤ D^q) :
    (∑ r ∈ Finset.range m, gridDelta y r * (∫ z, gridTopSum (r+1) (gridMatrixVector A e x z) ∂stdGaussianE d))
      ≤ gaussianMomentFactor q * D := by
  obtain ⟨hi,hm⟩ := gaussian_fixed_output_mean A x e he hqv.lt.le
  change Integrable (fun z => (∑ i, |gridMatrixVector A e x z i|^q)^(1/q)) (stdGaussianE d) at hi
  change (∫ z, (∑ i, |gridMatrixVector A e x z i|^q)^(1/q) ∂stdGaussianE d) ≤
    (∑ i, (rowSquare A x i)^q)^(1/q)*gaussianMomentFactor q at hm
  rw [gridWeightedTop_integral A e he x y]
  have H := integral_mono (gridSortedPair_integrable A e he x y) hi
    (fun z => gridSortedHolder_unit y (gridMatrixVector A e x z) hqv hy)
  refine H.trans (hm.trans ?_)
  have hroot : (∑ i, (rowSquare A x i)^q)^(1/q) ≤ D := by
    calc
      _ ≤ (D^q)^(1/q) := Real.rpow_le_rpow (by unfold rowSquare; positivity) hrow (div_nonneg zero_le_one hqv.pos.le)
      _ = D := by rw [← Real.rpow_mul hD,mul_one_div_cancel hqv.pos.ne',Real.rpow_one]
  exact (mul_le_mul_of_nonneg_right hroot (gaussianMomentFactor_nonneg q)).trans_eq (mul_comm D _)

/-- A standard real Gaussian has norm one in L². -/
theorem gaussianMomentFactor_two : gaussianMomentFactor 2 = 1 := by
  have H := variance_fun_id_gaussianReal (μ := (0:ℝ)) (v := (1:ℝ≥0))
  rw [variance_eq_integral (by fun_prop)] at H
  have H' : (∫ a, a^2 ∂gaussianReal 0 1) = 1 := by simpa using H
  unfold gaussianMomentFactor
  simp_rw [Real.rpow_two,sq_abs]
  rw [H',Real.one_rpow]

/-- The Gaussian moment factor is at most one up to exponent two. -/
theorem gaussianMomentFactor_le_one {q : ℝ} (hq : 0 < q) (hq2 : q ≤ 2) :
    gaussianMomentFactor q ≤ 1 := by
  let μ := gaussianReal 0 1
  have hi : MemLp (id : ℝ → ℝ) (2:ℝ≥0∞) μ := by
    exact_mod_cast (memLp_id_gaussianReal (μ := 0) (v := 1) (2:ℝ≥0))
  have H := grid_lpNorm_mono_exponent (f := (id : ℝ → ℝ))
    (s := ENNReal.ofReal q) (r := ENNReal.ofReal 2) (μ := μ)
    (ENNReal.ofReal_le_ofReal hq2) (by simpa using hi)
  rw [lpNorm_eq_integral_norm_rpow_toReal (ENNReal.ofReal_ne_zero_iff.mpr hq)
    ENNReal.ofReal_ne_top hi.aestronglyMeasurable,
    lpNorm_eq_integral_norm_rpow_toReal (by norm_num : ENNReal.ofReal 2 ≠ 0)
    ENNReal.ofReal_ne_top hi.aestronglyMeasurable,
    ENNReal.toReal_ofReal hq.le, ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 2)] at H
  simp only [id_eq,Real.norm_eq_abs] at H
  have H' : gaussianMomentFactor q ≤ gaussianMomentFactor 2 := by
    simpa [gaussianMomentFactor,one_div,μ] using H
  simpa only [gaussianMomentFactor_two] using H'

/-- The paired forward/transposed expectation contributions, with arbitrary
deterministic square-function bounds, on the same Gaussian space. -/
theorem gridWeightedTop_two_means {d m n : ℕ} (A : Fin m → Fin n → ℝ)
    (e : Fin m × Fin n → Fin d) (et : Fin n × Fin m → Fin d)
    (he : Function.Injective e) (het : Function.Injective et)
    (x : Fin n → ℝ) (y : Fin m → ℝ) {p q t v D1 D2 : ℝ}
    (hpt : p.HolderConjugate t) (hqv : q.HolderConjugate v) (hq2 : q ≤ 2)
    (hD1 : 0 ≤ D1) (hD2 : 0 ≤ D2) (hx : ∑ j, |x j|^p ≤ 1) (hy : ∑ i, |y i|^v ≤ 1)
    (hrow : ∑ i, (rowSquare A x i)^q ≤ D1^q)
    (hcol : ∑ j, (rowSquare (fun j i => A i j) y j)^t ≤ D2^t) :
    (∑ r ∈ Finset.range m, gridDelta y r * (∫ z, gridTopSum (r+1) (gridMatrixVector A e x z) ∂stdGaussianE d)) +
      (∑ r ∈ Finset.range n, gridDelta x r * (∫ z, gridTopSum (r+1) (gridMatrixVector (fun j i => A i j) et y z) ∂stdGaussianE d))
      ≤ D1 + gaussianMomentFactor t*D2 := by
  have H1 := gridWeightedTop_mean_bound A e he x y hqv hD1 hy hrow
  have H2 := gridWeightedTop_mean_bound (fun j i => A i j) et het y x hpt.symm hD2 hx hcol
  exact add_le_add (H1.trans (mul_le_of_le_one_left hD1 (gaussianMomentFactor_le_one hqv.pos hq2))) H2

#print axioms gridMagnitude_power_sum
#print axioms gridLP_unit_mono
#print axioms gridSortedHolder
#print axioms gridSortedHolder_unit
#print axioms gridSortedPair_integrable
#print axioms gridWeightedTop_mean_bound
#print axioms gaussianMomentFactor_two
#print axioms gaussianMomentFactor_le_one
#print axioms gridWeightedTop_two_means
end
end APSS
