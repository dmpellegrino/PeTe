import Mathlib.Analysis.Complex.AbsMax
import BHProgressions.ZZZBlaschkeContract
import BHProgressions.Polynomial

/-! Homogenize the finite Fejér band by adding one variable. Its
coefficient array is carried by an injective lift of the original
exponents; the homogeneous degree is exactly d+h. Contractivity follows
from the previously established band bound on the unit circle in the
extra variable and the one-variable maximum modulus principle. -/

noncomputable section
open scoped BigOperators
open Set Metric

namespace BHProgressions.BlaschkeHomogenize
open Blaschke
variable {ι : Type*} [Fintype ι]

/-- Exactly the nonzero band coefficients in the finite box. -/
def activeBand (ι : Type*) [Fintype ι] (h d : ℕ) : Finset (ι → ℕ) :=
  (taylorBox ι (d+h+1)).filter fun α => bandCoeff h d α ≠ 0

theorem active_degree {h d : ℕ} {α : ι → ℕ} (ha : α ∈ activeBand ι h d) :
    totalDegree α ≤ d+h := by
  by_contra! hn
  exact (Finset.mem_filter.mp ha).2 (bandCoeff_zero_of_degree_gt h d α hn)

theorem active_iff {h d : ℕ} {α : ι → ℕ} :
    α ∈ activeBand ι h d ↔ bandCoeff h d α ≠ 0 := by
  constructor
  · exact fun ha => (Finset.mem_filter.mp ha).2
  · intro ha
    refine Finset.mem_filter.mpr ⟨?_, ha⟩
    by_contra hb
    exact ha (bandCoeff_zero_outside_box h d α hb)

/-- Lift an exponent to one extra coordinate, with remaining degree
in the homogenizing variable. -/
def liftExponent (m : ℕ) (α : ι → ℕ) : Option ι →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i : Option ι => i.elim (m-totalDegree α) α)

@[simp] theorem liftExponent_none (m : ℕ) (α : ι → ℕ) :
    liftExponent m α none = m-totalDegree α := by
  simp [liftExponent]

@[simp] theorem liftExponent_some (m : ℕ) (α : ι → ℕ) (i : ι) :
    liftExponent m α (some i) = α i := by
  simp [liftExponent]

def liftEmbedding (m : ℕ) : (ι → ℕ) ↪ (Option ι →₀ ℕ) where
  toFun := liftExponent m
  inj' := by
    intro α β hab
    funext i
    have h := congrArg (fun a : Option ι →₀ ℕ => a (some i)) hab
    simpa using h

theorem lift_degree (m : ℕ) (α : ι → ℕ) (ha : totalDegree α ≤ m) :
    (liftExponent m α).degree = m := by
  rw [PolynomialBridge.degree_eq_sum, Fintype.sum_option]
  simp only [liftExponent_none, liftExponent_some]
  change m-totalDegree α + totalDegree α = m
  exact Nat.sub_add_cancel ha

/-- Actual polynomial in d original variables and the homogenizing variable. -/
def poly (ι : Type*) [Fintype ι] (h d : ℕ) : MvPolynomial (Option ι) ℂ :=
  ∑ α ∈ activeBand ι h d,
    MvPolynomial.monomial (liftExponent (d+h) α) (bandCoeff h d α : ℂ)

theorem poly_homogeneous (h d : ℕ) : (poly ι h d).IsHomogeneous (d+h) := by
  unfold poly
  apply MvPolynomial.IsHomogeneous.sum
  intro α ha
  exact MvPolynomial.isHomogeneous_monomial _ (lift_degree _ _ (active_degree ha))

theorem coeff_lift_of_mem (h d : ℕ) (α : ι → ℕ) (ha : α ∈ activeBand ι h d) :
    (poly ι h d).coeff (liftExponent (d+h) α) = (bandCoeff h d α : ℂ) := by
  classical
  unfold poly
  rw [MvPolynomial.coeff_sum]
  rw [Finset.sum_eq_single α]
  · simp
  · intro β _ hb
    have hne : liftExponent (d+h) β ≠ liftExponent (d+h) α :=
      fun he => hb ((liftEmbedding (d+h)).injective he)
    simp [MvPolynomial.coeff_monomial, hne]
  · exact fun hn => (hn ha).elim

theorem coeff_not_lift (h d : ℕ) (v : Option ι →₀ ℕ)
    (hv : v ∉ (activeBand ι h d).map (liftEmbedding (d+h))) :
    (poly ι h d).coeff v = 0 := by
  classical
  unfold poly
  rw [MvPolynomial.coeff_sum]
  apply Finset.sum_eq_zero
  intro α ha
  have hne : liftExponent (d+h) α ≠ v := by
    intro he
    exact hv (Finset.mem_map.mpr ⟨α, ha, he⟩)
  simp [MvPolynomial.coeff_monomial, hne]

theorem poly_support (h d : ℕ) :
    (poly ι h d).support = (activeBand ι h d).map (liftEmbedding (d+h)) := by
  classical
  ext v
  rw [MvPolynomial.mem_support_iff]
  constructor
  · intro hv
    by_contra hn
    exact hv (coeff_not_lift h d v hn)
  · intro hv
    obtain ⟨α, ha, rfl⟩ := Finset.mem_map.mp hv
    change (poly ι h d).coeff (liftExponent (d+h) α) ≠ 0
    rw [coeff_lift_of_mem h d α ha]
    exact_mod_cast (active_iff.mp ha)

theorem poly_support_card (h d : ℕ) :
    (poly ι h d).support.card = (activeBand ι h d).card := by
  rw [poly_support, Finset.card_map]

/-- The q-power of the coefficient norm transfers without loss or
multiplicity: one term for every nonzero original band coefficient. -/
theorem coefficient_q_sum (h d : ℕ) (q : ℝ) :
    PolynomialBridge.coefficientQSum (poly ι h d) q =
      ∑ α ∈ activeBand ι h d, (|bandCoeff h d α| : ℝ)^q := by
  unfold PolynomialBridge.coefficientQSum
  rw [poly_support, Finset.sum_map]
  apply Finset.sum_congr rfl
  intro α ha
  change ‖(poly ι h d).coeff (liftExponent (d+h) α)‖ ^ q = _
  rw [coeff_lift_of_mem h d α ha, Complex.norm_real, Real.norm_eq_abs]

theorem coefficient_sq_sum (h d : ℕ) (q : ℝ) :
    PolynomialBridge.coefficientNormSq (poly ι h d) q =
      (∑ α ∈ activeBand ι h d, (|bandCoeff h d α| : ℝ)^q)^(2/q) := by
  unfold PolynomialBridge.coefficientNormSq
  rw [coefficient_q_sum]; rfl

/-- For a positive power, zero coefficients can be included in the
full Cartesian box, as required by the mass estimate. -/
theorem coefficient_q_sum_box (h d : ℕ) (q : ℝ) (hq : 0 < q) :
    PolynomialBridge.coefficientQSum (poly ι h d) q =
      ∑ α ∈ taylorBox ι (d+h+1), (|bandCoeff h d α| : ℝ)^q := by
  rw [coefficient_q_sum]
  unfold activeBand
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro α hbox hna
  have hzero : bandCoeff h d α = 0 := by
    by_contra hn
    exact hna (Finset.mem_filter.mpr ⟨hbox, hn⟩)
  rw [hzero, abs_zero, Real.zero_rpow (ne_of_gt hq)]

theorem coefficient_sq_sum_box (h d : ℕ) (q : ℝ) (hq : 0 < q) :
    PolynomialBridge.coefficientNormSq (poly ι h d) q =
      (∑ α ∈ taylorBox ι (d+h+1), (|bandCoeff h d α| : ℝ)^q)^(2/q) := by
  unfold PolynomialBridge.coefficientNormSq
  rw [coefficient_q_sum_box h d q hq]; rfl

/-- Evaluation as a one-dimensional polynomial in the extra variable. -/
def evalLift (h d : ℕ) (z : ι → ℂ) (w : ℂ) : ℂ :=
  ∑ α ∈ activeBand ι h d,
    (bandCoeff h d α : ℂ) * w^(d+h-totalDegree α) * tensorMonomial α z

theorem eval_poly (h d : ℕ) (z : ι → ℂ) (w : ℂ) :
    MvPolynomial.eval (fun i : Option ι => i.elim w z) (poly ι h d) = evalLift h d z w := by
  unfold poly evalLift
  rw [MvPolynomial.eval_sum]
  apply Finset.sum_congr rfl
  intro α ha
  rw [MvPolynomial.eval_monomial,
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fintype.prod_option]
  simp only [liftExponent_none, liftExponent_some, Option.elim_none, Option.elim_some]
  unfold tensorMonomial
  ring

theorem band_eval_active (h d : ℕ) (z : ι → ℂ) :
    bandEval h d z = ∑ α ∈ activeBand ι h d, (bandCoeff h d α : ℂ)*tensorMonomial α z := by
  unfold bandEval activeBand
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro α hbox hna
  have hzero : bandCoeff h d α = 0 := by
    by_contra hn
    exact hna (Finset.mem_filter.mpr ⟨hbox, hn⟩)
  rw [hzero, Complex.ofReal_zero, zero_mul]

/-- Rotation identity for the homogenized polynomial. Valid for every
nonzero extra coordinate, not merely on the unit circle. -/
theorem evalLift_rotate (h d : ℕ) (z : ι → ℂ) (w : ℂ) (hw : w ≠ 0) :
    evalLift h d z w = w^(d+h) * bandEval h d (fun i => w⁻¹*z i) := by
  rw [band_eval_active, Finset.mul_sum]
  unfold evalLift
  apply Finset.sum_congr rfl
  intro α ha
  rw [tensorMonomial_rotate, inv_pow, pow_sub₀ w hw (active_degree ha)]
  ring

theorem evalLift_unit_bound (h d : ℕ) (z : ι → ℂ) (hz : ∀ i, ‖z i‖ ≤ 1)
    (w : ℂ) (hw : ‖w‖ = 1) : ‖evalLift h d z w‖ ≤ 1 := by
  have hw0 : w ≠ 0 := by
    intro h
    simp [h] at hw
  rw [evalLift_rotate h d z w hw0, norm_mul, norm_pow, hw, one_pow, one_mul]
  apply bandEval_norm_le_one
  intro i
  rw [norm_mul, norm_inv, hw, inv_one, one_mul]
  exact hz i

/-- Dependence on the extra variable is entire, by a finite sum of powers. -/
theorem evalLift_differentiable (h d : ℕ) (z : ι → ℂ) :
    Differentiable ℂ (fun w => evalLift h d z w) := by
  unfold evalLift
  fun_prop

/-- The exact norm bound throughout the full closed polydisc, by the
one-variable maximum modulus principle in the homogenizing variable. -/
theorem evalLift_bound (h d : ℕ) (z : ι → ℂ) (hz : ∀ i, ‖z i‖ ≤ 1)
    (w : ℂ) (hw : ‖w‖ ≤ 1) : ‖evalLift h d z w‖ ≤ 1 := by
  have hdiff : DiffContOnCl ℂ (fun v => evalLift h d z v) (ball (0:ℂ) 1) :=
    (evalLift_differentiable h d z).diffContOnCl
  have hw' : w ∈ closure (ball (0:ℂ) 1) := by
    rw [closure_ball _ (by norm_num : (1:ℝ) ≠ 0)]
    exact mem_closedBall_zero_iff.mpr hw
  apply Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hdiff _ hw'
  intro v hv
  exact evalLift_unit_bound h d z hz v
    (mem_sphere_zero_iff_norm.mp (frontier_ball_subset_sphere hv))

theorem poly_bound (h d : ℕ) (x : Option ι → ℂ) (hx : ∀ i, ‖x i‖ ≤ 1) :
    ‖MvPolynomial.eval x (poly ι h d)‖ ≤ 1 := by
  have heq : (fun i : Option ι => i.elim (x none) (fun j => x (some j))) = x := by
    funext i
    cases i <;> rfl
  rw [← heq, eval_poly]
  exact evalLift_bound h d (fun i => x (some i)) (fun i => hx (some i)) (x none) (hx none)

/-- If d>h, every active layer is strictly positive. -/
theorem active_positive_degree {h d : ℕ} (hd : h < d) {α : ι → ℕ}
    (ha : α ∈ activeBand ι h d) : 0 < totalDegree α := by
  by_contra! hn
  have hzero : totalDegree α = 0 := by omega
  have hdh : (h:ℝ)+1 ≤ (d:ℝ) := by
    exact_mod_cast (show h+1 ≤ d by omega)
  have hweight : fejerWeight h (((totalDegree α : ℕ):ℤ)-(d:ℤ)) = 0 := by
    apply fejerWeight_zero_of_abs_ge
    rw [hzero]
    push_cast
    simpa only [zero_sub, abs_neg, abs_of_nonneg (show 0 ≤ (d:ℝ) by positivity)] using hdh
  have hcoeff : bandCoeff h d α = 0 := by
    unfold bandCoeff
    change fejerWeight h (((totalDegree α : ℕ):ℤ)-(d:ℤ))*productCoeff α = 0
    rw [hweight, zero_mul]
  exact (active_iff.mp ha) hcoeff

/-- Every actual nonzero coefficient has another distinct coefficient of
exactly its modulus. In particular a largest coefficient cannot be unique. -/
theorem poly_coeff_competitor (h d : ℕ) (hd : 2 ≤ d) (hband : h < d)
    (a : Option (Fin d) →₀ ℕ) (ha : a ∈ (poly (Fin d) h d).support) :
    ∃ b ∈ (poly (Fin d) h d).support, b ≠ a ∧
      ‖(poly (Fin d) h d).coeff b‖ = ‖(poly (Fin d) h d).coeff a‖ := by
  classical
  rw [poly_support] at ha
  obtain ⟨α, hα, rfl⟩ := Finset.mem_map.mp ha
  obtain ⟨β, hne, hdegree, hsq⟩ :=
    bandCoeff_layer_competitor d (totalDegree α) h hd (active_positive_degree hband hα)
      α rfl
  have hβ : β ∈ activeBand (Fin d) h d := by
    apply active_iff.mpr
    intro hz
    rw [hz, zero_pow (by decide : (2:ℕ) ≠ 0)] at hsq
    have hz' : bandCoeff h d α = 0 := by
      by_contra hnn
      exact pow_ne_zero 2 hnn hsq.symm
    exact (active_iff.mp hα) hz'
  refine ⟨liftExponent (d+h) β, ?_, ?_, ?_⟩
  · rw [poly_support]
    exact Finset.mem_map.mpr ⟨β, hβ, rfl⟩
  · intro he
    exact hne ((liftEmbedding (d+h)).injective he)
  · change ‖(poly (Fin d) h d).coeff (liftExponent (d+h) β)‖ =
      ‖(poly (Fin d) h d).coeff (liftExponent (d+h) α)‖
    rw [coeff_lift_of_mem h d β hβ, coeff_lift_of_mem h d α hα,
      Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    have hh : |bandCoeff h d β|^2 = |bandCoeff h d α|^2 := by
      simpa only [sq_abs] using hsq
    exact (sq_eq_sq₀ (abs_nonneg _) (abs_nonneg _)).mp hh

end BHProgressions.BlaschkeHomogenize

#print axioms BHProgressions.BlaschkeHomogenize.active_degree
#print axioms BHProgressions.BlaschkeHomogenize.active_iff
#print axioms BHProgressions.BlaschkeHomogenize.liftExponent_none
#print axioms BHProgressions.BlaschkeHomogenize.liftExponent_some
#print axioms BHProgressions.BlaschkeHomogenize.lift_degree
#print axioms BHProgressions.BlaschkeHomogenize.poly_homogeneous
#print axioms BHProgressions.BlaschkeHomogenize.coeff_lift_of_mem
#print axioms BHProgressions.BlaschkeHomogenize.coeff_not_lift
#print axioms BHProgressions.BlaschkeHomogenize.poly_support
#print axioms BHProgressions.BlaschkeHomogenize.poly_support_card
#print axioms BHProgressions.BlaschkeHomogenize.coefficient_q_sum
#print axioms BHProgressions.BlaschkeHomogenize.coefficient_sq_sum
#print axioms BHProgressions.BlaschkeHomogenize.coefficient_q_sum_box
#print axioms BHProgressions.BlaschkeHomogenize.coefficient_sq_sum_box
#print axioms BHProgressions.BlaschkeHomogenize.eval_poly
#print axioms BHProgressions.BlaschkeHomogenize.band_eval_active
#print axioms BHProgressions.BlaschkeHomogenize.evalLift_rotate
#print axioms BHProgressions.BlaschkeHomogenize.evalLift_unit_bound
#print axioms BHProgressions.BlaschkeHomogenize.evalLift_differentiable
#print axioms BHProgressions.BlaschkeHomogenize.evalLift_bound
#print axioms BHProgressions.BlaschkeHomogenize.poly_bound
#print axioms BHProgressions.BlaschkeHomogenize.active_positive_degree
#print axioms BHProgressions.BlaschkeHomogenize.poly_coeff_competitor

end
