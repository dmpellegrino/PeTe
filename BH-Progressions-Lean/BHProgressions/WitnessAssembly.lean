import BHProgressions.Witness
import BHProgressions.Polynomial
import BHProgressions.PolydiscBound

/-! Integration of the actual polynomial witness (Theorem A(2)).
The input is a nontrivial midpoint of degree-m nonnegative exponent vectors.
No analytic premise about the polynomial norm is assumed: all earlier
estimates are invoked as theorems from their respective modules. -/

namespace BHProgressions.WitnessAssembly

open PolynomialBridge

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The progression contains a homogeneous polynomial whose coefficient
norm squared strictly exceeds its greatest squared modulus on the closed
unit polydisc. In particular, the restricted BH inequality with constant
one fails on any prescribed support containing these three monomials. -/
theorem progression_polynomial_obstruction
    (a c b : ι →₀ ℕ) (m : ℕ) (hm : 0 < m)
    (hmid : ∀ i, a i + b i = c i + c i) (hbc : b ≠ c)
    (ha : a.degree = m) (hc : c.degree = m) (hb : b.degree = m) :
    ∃ P : MvPolynomial ι ℂ,
      P.IsHomogeneous m ∧
      P.support = {a, c, b} ∧
      IsGreatest (Set.range fun z : Polydisc ι =>
        Complex.normSq (evalOnPolydisc P z))
        (1 + 4 * Witness.epsilon m ^ 2) ∧
      1 + 4 * Witness.epsilon m ^ 2 <
        coefficientNormSq P (Witness.bhExponent m) := by
  let e := Witness.epsilon m
  let q := Witness.bhExponent m
  obtain ⟨hHom, hSupport, hDelta, hCoeff⟩ :=
    homogeneous_progression_data a c b e q m (Witness.epsilon_pos m)
      hmid hbc ha hc hb
  refine ⟨witnessP a c b e, hHom, hSupport, ?_, ?_⟩
  · constructor
    · obtain ⟨z, hz⟩ := Witness.progressionEval_attained (intExponent c)
        (delta c b) hDelta e
      refine ⟨torusToPolydisc z, ?_⟩
      change Complex.normSq (evalOnPolydisc (witnessP a c b e) (torusToPolydisc z)) =
        1 + 4*e^2
      rw [evalOnPolydisc_witness_torus a c b e hmid z]
      exact hz
    · intro y hy
      obtain ⟨z, rfl⟩ := hy
      exact PolydiscBound.witnessP_polydisc_bound a c b e hmid z.val z.property
  · change 1 + 4*e^2 < coefficientNormSq (witnessP a c b e) q
    rw [hCoeff]
    exact Witness.coefficient_normSq_gt_max m hm


/-- The exact squared ratio of the manuscript's three-term homogeneous
witness, with its genuine support and attained polydisc maximum. -/
theorem progression_polynomial_exact_squared_ratio
    (a c b : ι →₀ ℕ) (m : ℕ) (hm : 0 < m)
    (hmid : ∀ i, a i + b i = c i + c i) (hbc : b ≠ c)
    (ha : a.degree = m) (hc : c.degree = m) (hb : b.degree = m) :
    ∃ P : MvPolynomial ι ℂ,
      P.IsHomogeneous m ∧
      P.support = {a, c, b} ∧
      IsGreatest (Set.range fun z : Polydisc ι =>
        Complex.normSq (evalOnPolydisc P z))
        (1 + 4 * Witness.epsilon m ^ 2) ∧
      coefficientNormSq P (Witness.bhExponent m) /
        (1 + 4 * Witness.epsilon m ^ 2) =
        Real.rpow (1 + Real.rpow 2 (1-(m : ℝ))) (1/(m : ℝ)) := by
  let e := Witness.epsilon m
  let q := Witness.bhExponent m
  obtain ⟨hHom, hSupport, hDelta, hCoeff⟩ :=
    homogeneous_progression_data a c b e q m (Witness.epsilon_pos m)
      hmid hbc ha hc hb
  refine ⟨witnessP a c b e, hHom, hSupport, ?_, ?_⟩
  · constructor
    · obtain ⟨z, hz⟩ := Witness.progressionEval_attained (intExponent c)
        (delta c b) hDelta e
      refine ⟨torusToPolydisc z, ?_⟩
      change Complex.normSq (evalOnPolydisc (witnessP a c b e) (torusToPolydisc z)) =
        1 + 4*e^2
      rw [evalOnPolydisc_witness_torus a c b e hmid z]
      exact hz
    · intro y hy
      obtain ⟨z, rfl⟩ := hy
      exact PolydiscBound.witnessP_polydisc_bound a c b e hmid z.val z.property
  · change coefficientNormSq (witnessP a c b e) q / (1 + 4*e^2) = _
    rw [hCoeff]
    exact Witness.squared_ratio m hm

/-- The ordinary (unsquared) ratio recovered from the exact squared
ratio by the nonnegative square root. -/
theorem progression_polynomial_exact_ratio
    (a c b : ι →₀ ℕ) (m : ℕ) (hm : 0 < m)
    (hmid : ∀ i, a i + b i = c i + c i) (hbc : b ≠ c)
    (ha : a.degree = m) (hc : c.degree = m) (hb : b.degree = m) :
    ∃ P : MvPolynomial ι ℂ,
      P.IsHomogeneous m ∧
      P.support = {a, c, b} ∧
      IsGreatest (Set.range fun z : Polydisc ι =>
        Complex.normSq (evalOnPolydisc P z))
        (1 + 4 * Witness.epsilon m ^ 2) ∧
      Real.sqrt (coefficientNormSq P (Witness.bhExponent m)) /
        Real.sqrt (1 + 4 * Witness.epsilon m ^ 2) =
        Real.rpow (1 + Real.rpow 2 (1-(m : ℝ))) (1/(2*(m : ℝ))) := by
  obtain ⟨P, hHom, hSupport, hMax, hRatio⟩ :=
    progression_polynomial_exact_squared_ratio a c b m hm hmid hbc ha hc hb
  refine ⟨P, hHom, hSupport, hMax, ?_⟩
  have hnonneg : 0 ≤ coefficientNormSq P (Witness.bhExponent m) := by
    unfold coefficientNormSq coefficientQSum
    exact Real.rpow_nonneg
      (Finset.sum_nonneg (fun i _ => Real.rpow_nonneg (norm_nonneg (P.coeff i)) _)) _
  rw [← Real.sqrt_div hnonneg, hRatio]
  let A : ℝ := 1 + Real.rpow 2 (1-(m : ℝ))
  have hA : 0 ≤ A := by
    dsimp [A]
    exact add_nonneg (by norm_num) (Real.rpow_nonneg (by norm_num) _)
  change Real.sqrt (A^(1/(m : ℝ))) = A^(1/(2*(m : ℝ)))
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hA]
  congr 1
  ring

end BHProgressions.WitnessAssembly

#print axioms BHProgressions.WitnessAssembly.progression_polynomial_obstruction

#print axioms BHProgressions.WitnessAssembly.progression_polynomial_exact_squared_ratio
#print axioms BHProgressions.WitnessAssembly.progression_polynomial_exact_ratio
