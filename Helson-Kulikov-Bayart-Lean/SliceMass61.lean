import Normalize61
import Slice61
import Mask61
noncomputable section
namespace Helson
open MeasureTheory Real Finset MvPolynomial
variable {n : ℕ} {p κ : ℝ}

theorem sliceMass61 (p κ : ℝ) (P : MvPolynomial (Fin n) ℂ)
    (S : Finset (Fin n)) (x : Fin n → ℂ) :
    (∫ y, polynomialDensity κ (maskPoly61 S x P) y ∂bergmanLaw n p) =
      marg61 p (polynomialDensity κ P) S x := by
  unfold marg61 polynomialDensity mask61
  simp_rw [mask_eval61]

theorem sliceCoord61 (p κ : ℝ) (P : MvPolynomial (Fin n) ℂ)
    (S : Finset (Fin n)) {i : Fin n} (hi : i ∉ S) (x : Fin n → ℂ) (z : ℂ) :
    marg61 p (polynomialDensity κ P) (insert i S) (Function.update x i z) =
    polynomialMarginal p κ (maskPoly61 S x P) i z := by
  unfold marg61 polynomialMarginal coordDensity polynomialDensity
  apply integral_congr_ae
  filter_upwards with y
  rw [mask_eval61]
  have e : mask61 (insert i S) (Function.update x i z) y =
      (fun j => if j ∈ S then x j else Function.update y i z j) := by
    ext j
    by_cases hj : j = i
    · subst j; simp [mask61,hi]
    · simp [mask61,hj]
  rw [e]

theorem raw_mass61 (hp : 1 < p) (hk : 1 < κ) (P : MvPolynomial (Fin n) ℂ)
    (i : Fin n) :
    (∫ z, polynomialMarginal p κ P i z ∂bergman p) =
      ∫ y, polynomialDensity κ P y ∂bergmanLaw n p := by
  letI := bergman_probability hp
  letI := bergman_law_probability n hp
  have h := put_preserving hp i
  have c := polynomial_cont hk P
  have hi := (h.integrable_comp c.aestronglyMeasurable).mpr (joint_cont_integrable hp c)
  have e := integral_map h.measurable.aemeasurable (c.aestronglyMeasurable
    (μ := Measure.map (putCoord i) ((bergmanLaw n p).prod (bergman p))))
  rw [h.map_eq] at e
  exact ((integral_prod_symm _ hi).symm.trans e.symm)

theorem norm_coord61 (hp : 1 < p) (hk : 1 < κ) (P : MvPolynomial (Fin n) ℂ)
    {a : ℝ} (ha : ∫ y, polynomialDensity κ P y ∂bergmanLaw n p = a) (i : Fin n) :
    ∀ᵐ z ∂bergman p, polynomialMarginal p κ P i z =
      a * polynomialMarginal p κ (normPoly61 κ a P) i z := by
  have hm := (raw_mass61 hp hk P i).trans ha
  have nn := poly_marginal_nonneg p κ P i
  rcases (show 0 ≤ a by rw [← hm]; exact integral_nonneg nn).eq_or_lt with h|h
  · have hz := (integral_eq_zero_iff_of_nonneg nn
      (disk_cont_integrable hp (poly_marginal_cont hp hk P i).continuousOn)).mp (hm.trans h.symm)
    filter_upwards [hz] with z hz'
    rw [← h,zero_mul]
    exact hz'
  filter_upwards with z
  unfold polynomialMarginal coordDensity
  simp_rw [normPoly61_density hk h P]
  rw [integral_div,mul_div_cancel₀ _ h.ne']

theorem deficit_coord61 (hp : 1 < p) (hk : 1 < κ) (hu : κ ≤ 2)
    (P : MvPolynomial (Fin n) ℂ)
    (hn : ∫ y, polynomialDensity κ P y ∂bergmanLaw n p = 1) (i : Fin n) :
    0 ≤ diskDeficit p (polynomialMarginal p κ P i) :=
  disk_nonneg_of_cuts hp (fun _ hz => (marginal_center_bounds hp hk P hn i hz).1)
    (marginal_cuts_of_levels hp hk P hn i (order_of_capacity disk_capacity hp hk hu P hn i))

end Helson
