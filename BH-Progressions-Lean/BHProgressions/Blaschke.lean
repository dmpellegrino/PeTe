import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Blaschke–Fejér ingredients for Theorem B(2)

Pellegrino–Teixeira, arXiv:2610.36887. This file starts the independent
nonuniformity construction: the Blaschke factor and its actual absolutely
convergent power series on the closed unit disc, the product bounds and
coefficient magnitudes, and elementary Fejér weights/layer multiplicity.
The Fejér convolution identity, geometric product moments, and the
asymptotic lower bound are separate steps, not assumed here.
-/

noncomputable section

open scoped BigOperators

namespace BHProgressions.Blaschke

/-- Manuscript parameter a = 2^(-1/2). -/
def base : ℝ := 1 / Real.sqrt 2

theorem base_pos : 0 < base := by
  unfold base
  positivity

theorem base_sq : base^2 = 1/2 := by
  unfold base
  rw [div_pow, Real.sq_sqrt (by norm_num : 0 ≤ (2 : ℝ))]
  norm_num

theorem base_lt_one : base < 1 := by
  by_contra! h
  have ht := mul_nonneg (sub_nonneg.mpr h)
    (show 0 ≤ base + 1 by linarith [base_pos])
  nlinarith [base_sq]

/-- Exact difference of the two squared complex moduli. -/
theorem normSq_difference (a : ℝ) (w : ℂ) :
    Complex.normSq (1 - (a : ℂ)*w) - Complex.normSq ((a : ℂ)-w) =
      (1-a^2)*(1-Complex.normSq w) := by
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.one_re, Complex.one_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

theorem normSq_le_one (w : ℂ) (hw : ‖w‖ ≤ 1) : Complex.normSq w ≤ 1 := by
  rw [Complex.normSq_eq_norm_sq]
  have hn := norm_nonneg w
  have h := mul_nonneg (sub_nonneg.mpr hw) (show 0 ≤ 1 + ‖w‖ by linarith)
  nlinarith

/-- The squared-modulus comparison on the closed unit disc. -/
theorem normSq_numerator_le (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (w : ℂ) (hw : ‖w‖ ≤ 1) :
    Complex.normSq ((a : ℂ)-w) ≤ Complex.normSq (1-(a : ℂ)*w) := by
  have haSq : a^2 ≤ 1 := by
    have h := mul_nonneg (sub_nonneg.mpr ha1) (show 0 ≤ 1+a by linarith)
    nlinarith
  have hh := mul_nonneg (sub_nonneg.mpr haSq)
    (sub_nonneg.mpr (normSq_le_one w hw))
  linarith [normSq_difference a w]

/-- Convert the squared comparison to the ordinary modulus comparison. -/
theorem norm_numerator_le (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (w : ℂ) (hw : ‖w‖ ≤ 1) :
    ‖(a : ℂ)-w‖ ≤ ‖1-(a : ℂ)*w‖ := by
  have h := normSq_numerator_le a ha0 ha1 w hw
  rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at h
  by_contra! hlt
  have hn1 := norm_nonneg ((a : ℂ)-w)
  have hn2 := norm_nonneg (1-(a : ℂ)*w)
  have hp := mul_pos (sub_pos.mpr hlt)
    (show 0 < ‖(a : ℂ)-w‖ + ‖1-(a : ℂ)*w‖ by linarith)
  nlinarith

theorem denominator_ne_zero (a : ℝ) (ha0 : 0 ≤ a) (ha : a < 1)
    (w : ℂ) (hw : ‖w‖ ≤ 1) : (1-(a : ℂ)*w) ≠ 0 := by
  intro h
  have he := sub_eq_zero.mp h
  have hn : ‖(a : ℂ)*w‖ = 1 := by rw [← he, norm_one]
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha0] at hn
  have hu := mul_le_mul_of_nonneg_left hw ha0
  linarith

/-- Generic one-dimensional Blaschke factor. -/
def factor (a : ℝ) (w : ℂ) : ℂ := ((a : ℂ)-w)/(1-(a : ℂ)*w)

theorem factor_norm_le_one (a : ℝ) (ha0 : 0 ≤ a) (ha : a < 1)
    (w : ℂ) (hw : ‖w‖ ≤ 1) : ‖factor a w‖ ≤ 1 := by
  have hd : 0 < ‖1-(a : ℂ)*w‖ :=
    norm_pos_iff.mpr (denominator_ne_zero a ha0 ha w hw)
  unfold factor
  rw [norm_div, div_le_iff₀ hd, one_mul]
  exact norm_numerator_le a ha0 ha.le w hw

/-- The norm bound is attained at the boundary point 1. -/
theorem factor_at_one (a : ℝ) (ha0 : 0 ≤ a) (ha : a < 1) :
    factor a 1 = -1 := by
  have hd := denominator_ne_zero a ha0 ha 1 (by norm_num)
  unfold factor
  have hd' : (1-(a : ℂ)) ≠ 0 := by simpa only [mul_one] using hd
  rw [mul_one, show (a : ℂ)-1 = -(1-(a : ℂ)) by ring,
    neg_div, div_self hd']

/-- Real Taylor coefficients: c0=a, c(j+1)=−a^(j+2), using a²=1/2. -/
def coeff : ℕ → ℝ
  | 0 => base
  | j+1 => -(base^(j+2))

theorem coeff_abs (j : ℕ) : |coeff j| = base^(j+1) := by
  cases j with
  | zero => simp [coeff, abs_of_pos base_pos]
  | succ k =>
    change |-(base^(k+2))| = base^(k+2)
    rw [abs_neg, abs_of_nonneg (pow_nonneg base_pos.le _)]

theorem base_pow_sq (n : ℕ) : (base^n)^2 = (1/2 : ℝ)^n := by
  rw [← pow_mul, Nat.mul_comm n 2, pow_mul, base_sq]

/-- Exact squared modulus of each coefficient. -/
theorem coeff_sq (j : ℕ) : (coeff j)^2 = (1/2 : ℝ)^(j+1) := by
  cases j with
  | zero => simpa [coeff] using base_sq
  | succ k =>
    change (-(base^(k+2)))^2 = (1/2 : ℝ)^(k+2)
    rw [neg_sq]
    exact base_pow_sq (k+2)

/-- The equivalent negative real power, as written in the manuscript. -/
theorem coeff_sq_rpow (j : ℕ) :
    (coeff j)^2 = Real.rpow 2 (-((j+1 : ℕ) : ℝ)) := by
  rw [coeff_sq]
  change (1/2 : ℝ)^(j+1) = (2 : ℝ)^(-((j+1 : ℕ) : ℝ))
  rw [Real.rpow_neg (by norm_num : 0 ≤ (2 : ℝ)), Real.rpow_natCast,
    ← inv_pow]
  norm_num

/-- A Taylor term of the one-variable complex series. -/
def coeffTerm (w : ℂ) (j : ℕ) : ℂ := (coeff j : ℂ)*w^j

/-- After the constant term, the series is precisely geometric. -/
theorem coeffTerm_succ (w : ℂ) (j : ℕ) :
    coeffTerm w (j+1) =
      (-((base : ℂ)^2)*w)*(((base : ℂ)*w)^j) := by
  change (↑(-(base^(j+2)) : ℝ) : ℂ)*w^(j+1) =
    (-((base : ℂ)^2)*w)*(((base : ℂ)*w)^j)
  push_cast
  simp only [pow_add, pow_one, mul_pow]
  ring

theorem geometric_norm_lt_one (w : ℂ) (hw : ‖w‖ ≤ 1) :
    ‖(base : ℂ)*w‖ < 1 := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos base_pos]
  have hm := mul_le_mul_of_nonneg_left hw base_pos.le
  linarith [base_lt_one]

/-- Evaluation of the head plus the geometric tail is the Blaschke factor. -/
theorem factor_geometric_identity (w : ℂ) (hw : ‖w‖ ≤ 1) :
    (-((base : ℂ)^2)*w)*(1-(base : ℂ)*w)⁻¹ + (base : ℂ) = factor base w := by
  have hd := denominator_ne_zero base base_pos.le base_lt_one w hw
  have hsq : (base : ℂ)^2 = (1/2 : ℂ) := by
    have h := congrArg (fun x : ℝ => (x : ℂ)) base_sq
    simpa only [Complex.ofReal_pow, Complex.ofReal_div, Complex.ofReal_one,
      Complex.ofReal_ofNat] using h
  have ht : 2*(base : ℂ)^2 = 1 := by rw [hsq]; norm_num
  unfold factor
  calc
    (-((base : ℂ)^2)*w)*(1-(base : ℂ)*w)⁻¹ + (base : ℂ) =
        ((-((base : ℂ)^2)*w) + (base : ℂ)*(1-(base : ℂ)*w)) /
          (1-(base : ℂ)*w) := by
      field_simp [hd]
    _ = ((base : ℂ)-w)/(1-(base : ℂ)*w) := by
      have hn : (-((base : ℂ)^2)*w) + (base : ℂ)*(1-(base : ℂ)*w) =
          (base : ℂ)-w := by
        calc
          (-((base : ℂ)^2)*w) + (base : ℂ)*(1-(base : ℂ)*w) =
              (base : ℂ)-(2*(base : ℂ)^2)*w := by ring
          _ = (base : ℂ)-w := by rw [ht, one_mul]
      rw [hn]

/-- Actual summation of the Taylor series on the closed unit disc. -/
theorem coeff_series_hasSum (w : ℂ) (hw : ‖w‖ ≤ 1) :
    HasSum (coeffTerm w) (factor base w) := by
  have hg := hasSum_geometric_of_norm_lt_one (geometric_norm_lt_one w hw)
  have htail : HasSum (fun j : ℕ => coeffTerm w (j+1))
      ((-((base : ℂ)^2)*w)*(1-(base : ℂ)*w)⁻¹) := by
    simpa only [coeffTerm_succ] using hg.mul_left (-((base : ℂ)^2)*w)
  have hfull := (hasSum_nat_add_iff 1).mp htail
  have hs : HasSum (coeffTerm w)
      ((-((base : ℂ)^2)*w)*(1-(base : ℂ)*w)⁻¹ + (base : ℂ)) := by
    simpa [coeffTerm, coeff] using hfull
  rw [← factor_geometric_identity w hw]
  exact hs

/-- Absolute value of a Taylor term, in exactly geometric form. -/
theorem norm_coeffTerm (w : ℂ) (j : ℕ) :
    ‖coeffTerm w j‖ = base * ‖(base : ℂ)*w‖^j := by
  simp only [coeffTerm, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    coeff_abs, norm_pow, abs_of_pos base_pos, mul_pow, pow_succ]
  ring

/-- Absolute convergence of the Taylor series on the entire closed unit disc. -/
theorem coeff_series_abs_hasSum (w : ℂ) (hw : ‖w‖ ≤ 1) :
    HasSum (fun j : ℕ => ‖coeffTerm w j‖)
      (base*(1-‖(base : ℂ)*w‖)⁻¹) := by
  have h := hasSum_geometric_of_lt_one (norm_nonneg ((base : ℂ)*w))
    (geometric_norm_lt_one w hw)
  simpa only [norm_coeffTerm] using h.mul_left base

section Product

variable {ι : Type*} [Fintype ι]

def productB (z : ι → ℂ) : ℂ := ∏ i, factor base (z i)

theorem productB_norm_le_one (z : ι → ℂ) (hz : ∀ i, ‖z i‖ ≤ 1) :
    ‖productB z‖ ≤ 1 := by
  unfold productB
  rw [norm_prod]
  exact Finset.prod_le_one (fun _ _ => norm_nonneg _) (fun i _ =>
    factor_norm_le_one base base_pos.le base_lt_one (z i) (hz i))

theorem productB_norm_at_one :
    ‖productB (fun _ : ι => (1 : ℂ))‖ = 1 := by
  unfold productB
  rw [norm_prod]
  simp [factor_at_one base base_pos.le base_lt_one]

/-- Product coefficient indexed by a nonnegative integer exponent vector. -/
def productCoeff (α : ι → ℕ) : ℝ := ∏ i, coeff (α i)

/-- Exact coefficient magnitude of the d-dimensional product. -/
theorem productCoeff_sq (α : ι → ℕ) :
    (productCoeff α)^2 = (1/2 : ℝ)^(Fintype.card ι + ∑ i, α i) := by
  have hs : (∑ i : ι, (α i + 1)) = Fintype.card ι + ∑ i, α i := by
    simp [Finset.sum_add_distrib, add_comm]
  unfold productCoeff
  rw [← Finset.prod_pow]
  simp_rw [coeff_sq]
  rw [Finset.prod_pow_eq_pow_sum, hs]

theorem productCoeff_sq_rpow (α : ι → ℕ) :
    (productCoeff α)^2 =
      Real.rpow 2 (-((Fintype.card ι + ∑ i, α i : ℕ) : ℝ)) := by
  rw [productCoeff_sq]
  change (1/2 : ℝ)^(Fintype.card ι + ∑ i, α i) =
    (2 : ℝ)^(-((Fintype.card ι + ∑ i, α i : ℕ) : ℝ))
  rw [Real.rpow_neg (by norm_num : 0 ≤ (2 : ℝ)),
    Real.rpow_natCast, ← inv_pow]
  norm_num

theorem productCoeff_sq_same_layer (α β : ι → ℕ)
    (h : (∑ i, α i) = ∑ i, β i) :
    (productCoeff α)^2 = (productCoeff β)^2 := by
  rw [productCoeff_sq, productCoeff_sq, h]

end Product

/-- Fejér weights appearing in the band truncation. -/
def fejerWeight (h : ℕ) (k : ℤ) : ℝ :=
  max (1 - |(k : ℝ)| / ((h : ℝ)+1)) 0

theorem fejerWeight_nonneg (h : ℕ) (k : ℤ) : 0 ≤ fejerWeight h k :=
  le_max_right _ _

theorem fejerWeight_le_one (h : ℕ) (k : ℤ) : fejerWeight h k ≤ 1 := by
  unfold fejerWeight
  apply max_le
  · have hh := div_nonneg (abs_nonneg (k : ℝ))
      (show 0 ≤ (h : ℝ)+1 by positivity)
    linarith
  · norm_num

theorem fejerWeight_even (h : ℕ) (k : ℤ) :
    fejerWeight h (-k) = fejerWeight h k := by
  simp [fejerWeight]

theorem fejerWeight_pos_of_abs_le (h : ℕ) (k : ℤ)
    (hk : |(k : ℝ)| ≤ (h : ℝ)) : 0 < fejerWeight h k := by
  have hh : 0 < (h : ℝ)+1 := by positivity
  have hd : |(k : ℝ)| / ((h : ℝ)+1) < 1 := by
    apply (div_lt_iff₀ hh).mpr
    linarith
  unfold fejerWeight
  exact lt_of_lt_of_le (by linarith : 0 < 1 - |(k : ℝ)| / ((h : ℝ)+1))
    (le_max_left _ _)

theorem fejerWeight_zero_of_abs_ge (h : ℕ) (k : ℤ)
    (hk : (h : ℝ)+1 ≤ |(k : ℝ)|) : fejerWeight h k = 0 := by
  have hh : 0 < (h : ℝ)+1 := by positivity
  have hd : 1 ≤ |(k : ℝ)| / ((h : ℝ)+1) := by
    apply (le_div_iff₀ hh).mpr
    simpa only [one_mul] using hk
  unfold fejerWeight
  exact max_eq_right (by linarith)

/-- Fejér kernel on the unit circle, written as a square. -/
def fejerKernel (h : ℕ) (w : ℂ) : ℝ :=
  Complex.normSq (∑ j ∈ Finset.range (h+1), w^j) / ((h : ℝ)+1)

theorem fejerKernel_nonneg (h : ℕ) (w : ℂ) : 0 ≤ fejerKernel h w := by
  unfold fejerKernel
  exact div_nonneg (Complex.normSq_nonneg _) (by positivity)

/-- The weighted product coefficient in the band. -/
def bandCoeff {ι : Type*} [Fintype ι] (h d : ℕ) (α : ι → ℕ) : ℝ :=
  fejerWeight h (((∑ i, α i : ℕ) : ℤ) - (d : ℤ))*productCoeff α

/-- Weighted coefficients on the same layer have equal squared modulus. -/
theorem bandCoeff_sq_same_layer {ι : Type*} [Fintype ι]
    (h d : ℕ) (α β : ι → ℕ) (hs : (∑ i, α i) = ∑ i, β i) :
    (bandCoeff h d α)^2 = (bandCoeff h d β)^2 := by
  unfold bandCoeff
  rw [mul_pow, mul_pow, hs, productCoeff_sq_same_layer α β hs]

/-- In any strictly positive layer and at least two dimensions, there are
two distinct exponent vectors of that degree. -/
theorem distinct_same_layer (d r : ℕ) (hd : 2 ≤ d) (hr : 0 < r) :
    ∃ α β : Fin d → ℕ, α ≠ β ∧ (∑ i, α i) = r ∧ (∑ i, β i) = r := by
  let i : Fin d := ⟨0, by omega⟩
  let j : Fin d := ⟨1, by omega⟩
  have hij : i ≠ j := by
    intro heq
    have hv := congrArg Fin.val heq
    change (0 : ℕ) = 1 at hv
    omega
  let α : Fin d → ℕ := fun k => if k = i then r else 0
  let β : Fin d → ℕ := fun k => if k = j then r else 0
  refine ⟨α, β, ?_, ?_, ?_⟩
  · intro heq
    have hv : r = 0 := by simpa [α, β, hij] using congrFun heq i
    exact hr.ne' hv
  · simp [α]
  · simp [β]

/-- Every exponent vector in a positive layer has a distinct competitor
in the same layer, and thus with the same weighted coefficient magnitude. -/
theorem bandCoeff_layer_competitor (d r h : ℕ) (hd : 2 ≤ d) (hr : 0 < r)
    (α : Fin d → ℕ) (hα : (∑ i, α i) = r) :
    ∃ β : Fin d → ℕ, β ≠ α ∧ (∑ i, β i) = r ∧
      (bandCoeff h d β)^2 = (bandCoeff h d α)^2 := by
  obtain ⟨x, y, hxy, hx, hy⟩ := distinct_same_layer d r hd hr
  by_cases hxa : x = α
  · refine ⟨y, ?_, hy, bandCoeff_sq_same_layer h d y α (hy.trans hα.symm)⟩
    intro hya
    exact hxy (hxa.trans hya.symm)
  · exact ⟨x, hxa, hx, bandCoeff_sq_same_layer h d x α (hx.trans hα.symm)⟩

end BHProgressions.Blaschke

#print axioms BHProgressions.Blaschke.base_pos
#print axioms BHProgressions.Blaschke.base_sq
#print axioms BHProgressions.Blaschke.base_lt_one
#print axioms BHProgressions.Blaschke.normSq_difference
#print axioms BHProgressions.Blaschke.normSq_le_one
#print axioms BHProgressions.Blaschke.normSq_numerator_le
#print axioms BHProgressions.Blaschke.norm_numerator_le
#print axioms BHProgressions.Blaschke.denominator_ne_zero
#print axioms BHProgressions.Blaschke.factor_norm_le_one
#print axioms BHProgressions.Blaschke.factor_at_one
#print axioms BHProgressions.Blaschke.coeff_abs
#print axioms BHProgressions.Blaschke.base_pow_sq
#print axioms BHProgressions.Blaschke.coeff_sq
#print axioms BHProgressions.Blaschke.coeff_sq_rpow
#print axioms BHProgressions.Blaschke.coeffTerm_succ
#print axioms BHProgressions.Blaschke.geometric_norm_lt_one
#print axioms BHProgressions.Blaschke.factor_geometric_identity
#print axioms BHProgressions.Blaschke.coeff_series_hasSum
#print axioms BHProgressions.Blaschke.norm_coeffTerm
#print axioms BHProgressions.Blaschke.coeff_series_abs_hasSum
#print axioms BHProgressions.Blaschke.productB_norm_le_one
#print axioms BHProgressions.Blaschke.productB_norm_at_one
#print axioms BHProgressions.Blaschke.productCoeff_sq
#print axioms BHProgressions.Blaschke.productCoeff_sq_rpow
#print axioms BHProgressions.Blaschke.productCoeff_sq_same_layer
#print axioms BHProgressions.Blaschke.fejerWeight_nonneg
#print axioms BHProgressions.Blaschke.fejerWeight_le_one
#print axioms BHProgressions.Blaschke.fejerWeight_even
#print axioms BHProgressions.Blaschke.fejerWeight_pos_of_abs_le
#print axioms BHProgressions.Blaschke.fejerWeight_zero_of_abs_ge
#print axioms BHProgressions.Blaschke.fejerKernel_nonneg
#print axioms BHProgressions.Blaschke.bandCoeff_sq_same_layer
#print axioms BHProgressions.Blaschke.distinct_same_layer
#print axioms BHProgressions.Blaschke.bandCoeff_layer_competitor

end
