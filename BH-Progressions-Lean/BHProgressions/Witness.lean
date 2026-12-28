import Mathlib.Algebra.Group.AddChar
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Calculus.DiffContOnCl
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# Progression witness on the unit torus

Pellegrino–Teixeira, arXiv:2610.36887, progression-witness lemma.
A torus monomial is represented by a product of integer powers in Circle.
This module constructs and bounds the actual three-term torus function
and proves the scalar coefficient-norm comparison. The eventual bridge
to a finite-support homogeneous polynomial, and the identification of
the torus maximum with the polydisc supremum, are separate tasks.
-/

noncomputable section

open scoped BigOperators

namespace BHProgressions.Witness

/-- Exact squared absolute value of the normalized three-term expression. -/
theorem normalized_normSq (e : ℝ) (w : ℂ) (hw : Complex.normSq w = 1) :
    Complex.normSq (1 + (e : ℂ) * w - (e : ℂ) * w⁻¹) =
      1 + 4 * e^2 * w.im^2 := by
  rw [Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.one_re, Complex.one_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.inv_re, Complex.inv_im,
    hw, div_one]
  ring

/-- Upper bound valid for every phase on the unit circle. -/
theorem normalized_bound (e : ℝ) (w : ℂ) (hw : Complex.normSq w = 1) :
    Complex.normSq (1 + (e : ℂ) * w - (e : ℂ) * w⁻¹) ≤
      1 + 4 * e^2 := by
  rw [normalized_normSq e w hw]
  rw [Complex.normSq_apply] at hw
  have hy : w.im^2 ≤ 1 := by nlinarith [sq_nonneg w.re]
  have hp := mul_nonneg (sq_nonneg e) (sub_nonneg.mpr hy)
  nlinarith

/-- The bound is attained at the phase i. -/
theorem normalized_at_I (e : ℝ) :
    Complex.normSq (1 + (e : ℂ) * Complex.I - (e : ℂ) * Complex.I⁻¹) =
      1 + 4 * e^2 := by
  have hI : Complex.normSq Complex.I = 1 :=
    by norm_num [Complex.normSq_apply, Complex.I_re, Complex.I_im]
  rw [normalized_normSq e Complex.I hI]
  norm_num [Complex.I_im]

/-- Every nonzero integer power map of the unit circle is surjective.
Uses the circle exponential and a real argument divided by the exponent. -/
theorem circle_zpow_surjective (k : ℤ) (hk : k ≠ 0) :
    Function.Surjective (fun z : Circle => z ^ k) := by
  intro w
  let t : ℝ := Complex.arg (w : ℂ) / (k : ℝ)
  have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast hk
  have hmap := map_zsmul Circle.expHom k t
  change Circle.exp (k • t) = (Circle.exp t) ^ k at hmap
  have hs : k • t = Complex.arg (w : ℂ) := by
    rw [zsmul_eq_mul]
    dsimp [t]
    field_simp [hkR]
  refine ⟨Circle.exp t, ?_⟩
  change (Circle.exp t) ^ k = w
  rw [← hmap, hs, Circle.exp_arg]

section FiniteTorus

variable {ι : Type*} [Fintype ι]

/-- Monomial (a character) on the unit torus, with integer exponents. -/
def torusChar (β : ι → ℤ) (z : ι → Circle) : Circle :=
  ∏ i, (z i) ^ (β i)

theorem torusChar_add (α β : ι → ℤ) (z : ι → Circle) :
    torusChar (α + β) z = torusChar α z * torusChar β z := by
  simp only [torusChar, Pi.add_apply, zpow_add, Finset.prod_mul_distrib]

theorem torusChar_neg (β : ι → ℤ) (z : ι → Circle) :
    torusChar (-β) z = (torusChar β z)⁻¹ := by
  simp only [torusChar, Pi.neg_apply, zpow_neg, Finset.prod_inv_distrib]

theorem torusChar_sub (α β : ι → ℤ) (z : ι → Circle) :
    torusChar (α - β) z = torusChar α z * (torusChar β z)⁻¹ := by
  rw [sub_eq_add_neg, torusChar_add, torusChar_neg]

omit [Fintype ι] in
/-- A nonzero integer vector has a nonzero coordinate. -/
theorem exists_ne_zero_coordinate (β : ι → ℤ) (hβ : β ≠ 0) :
    ∃ i, β i ≠ 0 := by
  by_contra! h
  apply hβ
  funext i
  exact h i

/-- A character with nonzero frequency vector realizes every unit phase. -/
theorem torusChar_surjective (β : ι → ℤ) (hβ : β ≠ 0) :
    Function.Surjective (torusChar β) := by
  classical
  intro w
  obtain ⟨k, hk⟩ := exists_ne_zero_coordinate β hβ
  obtain ⟨v, hv⟩ := circle_zpow_surjective (β k) hk w
  refine ⟨fun j => if j = k then v else 1, ?_⟩
  calc
    torusChar β (fun j => if j = k then v else 1) =
        (if k = k then v else 1) ^ β k := by
      unfold torusChar
      refine Finset.prod_eq_single k ?_ ?_
      · intro j _ hj
        simp [hj]
      · simp
    _ = w := by simpa using hv

/-- P_e(z) = z^alpha + e*z^(alpha+beta) - e*z^(alpha-beta). -/
def progressionEval (α β : ι → ℤ) (e : ℝ) (z : ι → Circle) : ℂ :=
  (torusChar α z : ℂ) +
    (e : ℂ) * (torusChar (α + β) z : ℂ) -
    (e : ℂ) * (torusChar (α - β) z : ℂ)

theorem progressionEval_factor (α β : ι → ℤ) (e : ℝ) (z : ι → Circle) :
    progressionEval α β e z =
      (torusChar α z : ℂ) *
        (1 + (e : ℂ) * (torusChar β z : ℂ) -
          (e : ℂ) * (torusChar β z : ℂ)⁻¹) := by
  unfold progressionEval
  rw [torusChar_add, torusChar_sub]
  simp only [Circle.coe_mul, Circle.coe_inv]
  ring

theorem progressionEval_bound (α β : ι → ℤ) (e : ℝ) (z : ι → Circle) :
    Complex.normSq (progressionEval α β e z) ≤ 1 + 4 * e^2 := by
  rw [progressionEval_factor, Complex.normSq_mul, Circle.normSq_coe, one_mul]
  exact normalized_bound e _ (Circle.normSq_coe _)

/-- The upper bound is attained on the torus when beta is nonzero. -/
theorem progressionEval_attained (α β : ι → ℤ) (hβ : β ≠ 0) (e : ℝ) :
    ∃ z : ι → Circle,
      Complex.normSq (progressionEval α β e z) = 1 + 4 * e^2 := by
  have hi : (Circle.exp (Real.pi / 2) : ℂ) = Complex.I := by
    rw [Circle.coe_exp, Complex.ofReal_div, Complex.ofReal_ofNat]
    exact Complex.exp_pi_div_two_mul_I
  obtain ⟨z, hz⟩ := torusChar_surjective β hβ (Circle.exp (Real.pi / 2))
  refine ⟨z, ?_⟩
  rw [progressionEval_factor, Complex.normSq_mul, Circle.normSq_coe, one_mul,
    hz, hi]
  exact normalized_at_I e

/-- Exact greatest squared modulus of P_e on the torus. -/
theorem progressionEval_maximum (α β : ι → ℤ) (hβ : β ≠ 0) (e : ℝ) :
    IsGreatest (Set.range fun z : ι → Circle =>
      Complex.normSq (progressionEval α β e z)) (1 + 4 * e^2) := by
  refine ⟨progressionEval_attained α β hβ e, ?_⟩
  intro y hy
  obtain ⟨z, rfl⟩ := hy
  exact progressionEval_bound α β e z

end FiniteTorus

/-- Choice ε² = 2^(-(m+1)) used in the progression witness. -/
def epsilon (m : ℕ) : ℝ := Real.rpow 2 (-((m : ℝ) + 1) / 2)

/-- Polynomial Bohnenblust–Hille exponent. -/
def bhExponent (m : ℕ) : ℝ := 2 * (m : ℝ) / ((m : ℝ) + 1)

theorem epsilon_pos (m : ℕ) : 0 < epsilon m := by
  unfold epsilon
  exact Real.rpow_pos_of_pos (by norm_num) _

theorem epsilon_sq (m : ℕ) :
    epsilon m ^ 2 = Real.rpow 2 (-((m : ℝ) + 1)) := by
  change ((2:ℝ)^(-((m:ℝ)+1)/2))^2 = (2:ℝ)^(-((m:ℝ)+1))
  rw [← Real.rpow_two, ← Real.rpow_mul (by norm_num : 0 ≤ (2 : ℝ))]
  congr 1
  ring

theorem epsilon_rpow_bhExponent (m : ℕ) :
    Real.rpow (epsilon m) (bhExponent m) = Real.rpow 2 (-(m : ℝ)) := by
  have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
  have h : (-((m : ℝ) + 1) / 2) * bhExponent m = -(m : ℝ) := by
    unfold bhExponent
    field_simp [hm1]
    ring
  change ((2:ℝ)^(-((m:ℝ)+1)/2))^(bhExponent m) = (2:ℝ)^(-(m:ℝ))
  rw [← Real.rpow_mul (by norm_num : 0 ≤ (2 : ℝ)), h]

theorem epsilon_sq_scaled (m : ℕ) :
    4 * epsilon m ^ 2 = Real.rpow 2 (1 - (m : ℝ)) := by
  rw [epsilon_sq]
  change 4 * (2:ℝ)^(-((m:ℝ)+1)) = (2:ℝ)^(1-(m:ℝ))
  have h : (1 - (m : ℝ)) = 2 + -((m : ℝ) + 1) := by ring
  rw [h, Real.rpow_add (by norm_num : 0 < (2 : ℝ)), Real.rpow_two]
  norm_num

theorem epsilon_rpow_scaled (m : ℕ) :
    2 * Real.rpow (epsilon m) (bhExponent m) =
      Real.rpow 2 (1 - (m : ℝ)) := by
  rw [epsilon_rpow_bhExponent]
  change 2 * (2:ℝ)^(-(m:ℝ)) = (2:ℝ)^(1-(m:ℝ))
  have h : (1 - (m : ℝ)) = 1 + -(m : ℝ) := by ring
  rw [h, Real.rpow_add (by norm_num : 0 < (2 : ℝ)), Real.rpow_one]

/-- Exact square of the claimed ratio for the three nonzero coefficients
1, ε, −ε and the already computed maximum squared torus modulus. -/
theorem squared_ratio (m : ℕ) (hm : 0 < m) :
    Real.rpow (1 + 2 * Real.rpow (epsilon m) (bhExponent m))
      (2 / bhExponent m) / (1 + 4 * epsilon m ^ 2) =
    Real.rpow (1 + Real.rpow 2 (1 - (m : ℝ))) (1 / (m : ℝ)) := by
  rw [epsilon_rpow_scaled, epsilon_sq_scaled]
  let A : ℝ := 1 + (2:ℝ)^(1 - (m : ℝ))
  change A^(2 / bhExponent m) / A = A^(1 / (m : ℝ))
  have hpow := Real.rpow_pos_of_pos (by norm_num : 0 < (2 : ℝ)) (1 - (m : ℝ))
  have hA : 0 < A := by dsimp [A]; linarith
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
  have hExp : 2 / bhExponent m - 1 = 1 / (m : ℝ) := by
    unfold bhExponent
    field_simp [hmR.ne', hm1]
    ring
  rw [← Real.rpow_sub_one hA.ne', hExp]

theorem squared_ratio_gt_one (m : ℕ) (hm : 0 < m) :
    1 < Real.rpow (1 + 2 * Real.rpow (epsilon m) (bhExponent m))
      (2 / bhExponent m) / (1 + 4 * epsilon m ^ 2) := by
  rw [squared_ratio m hm]
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  apply Real.one_lt_rpow
  · change 1 < 1 + (2:ℝ)^(1-(m:ℝ))
    have hpow := Real.rpow_pos_of_pos (by norm_num : 0 < (2 : ℝ)) (1 - (m : ℝ))
    linarith
  · positivity

/-- The squared coefficient norm is strictly larger than the squared
maximum torus modulus for this choice of epsilon. -/
theorem coefficient_normSq_gt_max (m : ℕ) (hm : 0 < m) :
    1 + 4 * epsilon m ^ 2 <
      Real.rpow (1 + 2 * Real.rpow (epsilon m) (bhExponent m))
        (2 / bhExponent m) := by
  have hd : 0 < 1 + 4 * epsilon m ^ 2 := by positivity
  have h := (lt_div_iff₀ hd).mp (squared_ratio_gt_one m hm)
  simpa only [one_mul] using h

/-- The three-term progression torus obstruction in squared-norm form.
The three-coefficient expression is explicit; translating to a full
homogeneous polynomial on the polydisc remains a separate bridge. -/
theorem progression_obstruction {ι : Type*} [Fintype ι] (α β : ι → ℤ)
    (hβ : β ≠ 0) (m : ℕ) (hm : 0 < m) :
    IsGreatest (Set.range fun z : ι → Circle =>
      Complex.normSq (progressionEval α β (epsilon m) z))
      (1 + 4 * epsilon m ^ 2) ∧
    1 + 4 * epsilon m ^ 2 <
      Real.rpow (1 + 2 * Real.rpow (epsilon m) (bhExponent m))
        (2 / bhExponent m) := by
  exact ⟨progressionEval_maximum α β hβ (epsilon m), coefficient_normSq_gt_max m hm⟩

end BHProgressions.Witness

#print axioms BHProgressions.Witness.normalized_normSq
#print axioms BHProgressions.Witness.normalized_bound
#print axioms BHProgressions.Witness.normalized_at_I
#print axioms BHProgressions.Witness.circle_zpow_surjective
#print axioms BHProgressions.Witness.torusChar_add
#print axioms BHProgressions.Witness.torusChar_neg
#print axioms BHProgressions.Witness.torusChar_sub
#print axioms BHProgressions.Witness.exists_ne_zero_coordinate
#print axioms BHProgressions.Witness.torusChar_surjective
#print axioms BHProgressions.Witness.progressionEval_factor
#print axioms BHProgressions.Witness.progressionEval_bound
#print axioms BHProgressions.Witness.progressionEval_attained
#print axioms BHProgressions.Witness.progressionEval_maximum
#print axioms BHProgressions.Witness.epsilon_pos
#print axioms BHProgressions.Witness.epsilon_sq
#print axioms BHProgressions.Witness.epsilon_rpow_bhExponent
#print axioms BHProgressions.Witness.epsilon_sq_scaled
#print axioms BHProgressions.Witness.epsilon_rpow_scaled
#print axioms BHProgressions.Witness.squared_ratio
#print axioms BHProgressions.Witness.squared_ratio_gt_one
#print axioms BHProgressions.Witness.coefficient_normSq_gt_max
#print axioms BHProgressions.Witness.progression_obstruction

end
