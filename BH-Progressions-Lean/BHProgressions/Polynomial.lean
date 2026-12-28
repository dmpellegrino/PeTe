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
# Polynomial bridge for the three-term progression witness

This standalone file uses actual MvPolynomial terms and nonnegative
finitely supported exponent vectors. Its torusChar and progressionEval
definitions are deliberately identical to the two definitions of
PAWitness.lean after transporting a natural exponent to the corresponding
integer vector. This avoids a cross-file import dependency during isolated
CI runs while recording exactly the bridge needed for that module.

The closed-polydisc domain and torus restriction are explicit. Equality
between the maximum on the torus and the supremum on the polydisc is not
assumed or claimed here.
-/

noncomputable section

open scoped BigOperators

namespace BHProgressions.PolynomialBridge

variable {ι : Type*}

/-- The natural exponent vector viewed as an integer vector. -/
def intExponent (a : ι →₀ ℕ) : ι → ℤ := fun i => (a i : ℤ)

/-- Integer displacement from the center to the right endpoint. -/
def delta (c b : ι →₀ ℕ) : ι → ℤ := intExponent b - intExponent c

theorem intExponent_right (c b : ι →₀ ℕ) :
    intExponent b = intExponent c + delta c b := by
  funext i
  simp only [delta, Pi.add_apply, Pi.sub_apply]
  ring

theorem intExponent_left (a c b : ι →₀ ℕ)
    (hmid : ∀ i, a i + b i = c i + c i) :
    intExponent a = intExponent c - delta c b := by
  funext i
  have hi : (a i : ℤ) + (b i : ℤ) = (c i : ℤ) + (c i : ℤ) := by
    exact_mod_cast hmid i
  simp only [delta, intExponent, Pi.sub_apply]
  omega

/-- A nontrivial progression has nonzero displacement. -/
theorem delta_ne_zero (c b : ι →₀ ℕ) (hbc : b ≠ c) :
    delta c b ≠ 0 := by
  intro h
  apply hbc
  apply Finsupp.ext
  intro i
  have hi := congrFun h i
  change (b i : ℤ) - (c i : ℤ) = 0 at hi
  omega

/-- The midpoint condition and nontriviality imply pairwise distinctness. -/
theorem progression_distinct (a c b : ι →₀ ℕ)
    (hmid : ∀ i, a i + b i = c i + c i) (hbc : b ≠ c) :
    a ≠ c ∧ a ≠ b ∧ c ≠ b := by
  refine ⟨?_, ?_, Ne.symm hbc⟩
  · intro hac
    apply hbc
    apply Finsupp.ext
    intro i
    have hi := hmid i
    rw [hac] at hi
    omega
  · intro hab
    apply hbc
    apply Finsupp.ext
    intro i
    have hi := hmid i
    rw [hab] at hi
    omega

/-- Actual three-term multivariate polynomial, not merely a torus expression. -/
def witnessP (a c b : ι →₀ ℕ) (e : ℝ) : MvPolynomial ι ℂ :=
  MvPolynomial.monomial c 1 +
    MvPolynomial.monomial b (e : ℂ) +
    MvPolynomial.monomial a (-(e : ℂ))

/-- The three-term polynomial has the common degree of its monomials. -/
theorem witnessP_homogeneous (a c b : ι →₀ ℕ) (e : ℝ) (m : ℕ)
    (ha : a.degree = m) (hc : c.degree = m) (hb : b.degree = m) :
    (witnessP a c b e).IsHomogeneous m := by
  unfold witnessP
  exact ((MvPolynomial.isHomogeneous_monomial (1 : ℂ) hc).add
    (MvPolynomial.isHomogeneous_monomial (e : ℂ) hb)).add
    (MvPolynomial.isHomogeneous_monomial (-(e : ℂ)) ha)

section Finite

variable [Fintype ι]

/-- Degree equals the sum of all exponents for a finite variable set. -/
theorem degree_eq_sum (a : ι →₀ ℕ) : a.degree = ∑ i, a i := by
  change a.sum (fun _ n => n) = ∑ i, a i
  exact Finsupp.sum_fintype a _ (fun _ => rfl)

/-- Arithmetic midpoints preserve the average total degree. -/
theorem degree_midpoint (a c b : ι →₀ ℕ)
    (hmid : ∀ i, a i + b i = c i + c i) :
    a.degree + b.degree = c.degree + c.degree := by
  simp only [degree_eq_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _ => hmid i)

/-- For a progression, common center/right degree already forces the
left endpoint to have that degree. -/
theorem witnessP_homogeneous_of_midpoint (a c b : ι →₀ ℕ) (e : ℝ) (m : ℕ)
    (hmid : ∀ i, a i + b i = c i + c i)
    (hc : c.degree = m) (hb : b.degree = m) :
    (witnessP a c b e).IsHomogeneous m := by
  have hdeg := degree_midpoint a c b hmid
  have ha : a.degree = m := by omega
  exact witnessP_homogeneous a c b e m ha hc hb

/-- Same torus character definition as in the standalone witness module. -/
def torusChar (γ : ι → ℤ) (z : ι → Circle) : Circle :=
  ∏ i, z i ^ γ i

/-- A natural-exponent torus character agrees with the ordinary monomial. -/
theorem torusChar_nat (a : ι →₀ ℕ) (z : ι → Circle) :
    (torusChar (intExponent a) z : ℂ) =
      a.prod (fun i n => (z i : ℂ) ^ n) := by
  unfold torusChar intExponent
  simp only [zpow_natCast]
  calc
    ((∏ i, z i ^ a i : Circle) : ℂ) =
        Circle.coeHom (∏ i, z i ^ a i) := rfl
    _ = ∏ i, Circle.coeHom (z i ^ a i) := map_prod _ _ _
    _ = ∏ i, (z i : ℂ) ^ a i := by
      apply Finset.prod_congr rfl
      intro i hi
      exact map_pow Circle.coeHom (z i) (a i)
    _ = a.prod (fun i n => (z i : ℂ) ^ n) :=
      (Finsupp.prod_fintype a _ (fun _ => pow_zero _)).symm

theorem eval_monomial_torus (a : ι →₀ ℕ) (r : ℂ) (z : ι → Circle) :
    MvPolynomial.eval (fun i => (z i : ℂ)) (MvPolynomial.monomial a r) =
      r * (torusChar (intExponent a) z : ℂ) := by
  rw [MvPolynomial.eval_monomial, torusChar_nat]

/-- Same normalized progression expression as in the witness module. -/
def progressionEval (α β : ι → ℤ) (e : ℝ) (z : ι → Circle) : ℂ :=
  (torusChar α z : ℂ) +
    (e : ℂ) * (torusChar (α + β) z : ℂ) -
    (e : ℂ) * (torusChar (α - β) z : ℂ)

/-- The actual natural-exponent polynomial evaluates to the torus expression
whose maximum and obstruction were computed in the witness module. -/
theorem eval_witnessP_torus (a c b : ι →₀ ℕ) (e : ℝ)
    (hmid : ∀ i, a i + b i = c i + c i) (z : ι → Circle) :
    MvPolynomial.eval (fun i => (z i : ℂ)) (witnessP a c b e) =
      progressionEval (intExponent c) (delta c b) e z := by
  unfold witnessP progressionEval
  simp only [MvPolynomial.eval_add, eval_monomial_torus, one_mul, neg_mul,
    intExponent_left a c b hmid, intExponent_right c b, sub_eq_add_neg]

/-- Closed unit polydisc in the variables ι. -/
def Polydisc (ι : Type*) := {z : ι → ℂ // ∀ i, ‖z i‖ ≤ 1}

/-- The distinguished boundary is contained in the closed unit polydisc. -/
def torusToPolydisc (z : ι → Circle) : Polydisc ι :=
  ⟨fun i => (z i : ℂ), fun i => le_of_eq (Circle.norm_coe (z i))⟩

def evalOnPolydisc (P : MvPolynomial ι ℂ) (z : Polydisc ι) : ℂ :=
  MvPolynomial.eval z.val P

omit [Fintype ι] in
/-- Restriction of polynomial evaluation to the distinguished boundary. -/
theorem evalOnPolydisc_torus (P : MvPolynomial ι ℂ) (z : ι → Circle) :
    evalOnPolydisc P (torusToPolydisc z) =
      MvPolynomial.eval (fun i => (z i : ℂ)) P := rfl

theorem evalOnPolydisc_witness_torus (a c b : ι →₀ ℕ) (e : ℝ)
    (hmid : ∀ i, a i + b i = c i + c i) (z : ι → Circle) :
    evalOnPolydisc (witnessP a c b e) (torusToPolydisc z) =
      progressionEval (intExponent c) (delta c b) e z := by
  rw [evalOnPolydisc_torus, eval_witnessP_torus a c b e hmid]

end Finite

section Coefficients

variable [DecidableEq ι]

/-- Exact coefficient formula at an arbitrary exponent. -/
theorem coeff_witnessP (a c b d : ι →₀ ℕ) (e : ℝ) :
    (witnessP a c b e).coeff d =
      (if c = d then (1 : ℂ) else 0) +
      (if b = d then (e : ℂ) else 0) +
      (if a = d then -(e : ℂ) else 0) := by
  simp only [witnessP, MvPolynomial.coeff_add, MvPolynomial.coeff_monomial]

theorem coeff_center (a c b : ι →₀ ℕ) (e : ℝ) (hac : a ≠ c) (hbc : b ≠ c) :
    (witnessP a c b e).coeff c = 1 := by
  rw [coeff_witnessP]
  simp [hac, hbc]

theorem coeff_right (a c b : ι →₀ ℕ) (e : ℝ) (hab : a ≠ b) (hcb : c ≠ b) :
    (witnessP a c b e).coeff b = (e : ℂ) := by
  rw [coeff_witnessP]
  simp [hab, hcb]

theorem coeff_left (a c b : ι →₀ ℕ) (e : ℝ) (hac : a ≠ c) (hab : a ≠ b) :
    (witnessP a c b e).coeff a = -(e : ℂ) := by
  rw [coeff_witnessP]
  simp [Ne.symm hac, Ne.symm hab]

/-- The monomial support is exactly the three distinct exponents, provided
epsilon is nonzero. -/
theorem support_witnessP (a c b : ι →₀ ℕ) (e : ℝ) (he : e ≠ 0)
    (hac : a ≠ c) (hab : a ≠ b) (hcb : c ≠ b) :
    (witnessP a c b e).support = {a, c, b} := by
  have heC : (e : ℂ) ≠ 0 := by exact_mod_cast he
  ext k
  rw [MvPolynomial.mem_support_iff]
  by_cases hka : k = a
  · subst k
    simp [coeff_left a c b e hac hab, heC]
  · by_cases hkc : k = c
    · subst k
      simp [coeff_center a c b e hac (Ne.symm hcb)]
    · by_cases hkb : k = b
      · subst k
        simp [coeff_right a c b e hab hcb, heC]
      · simp [coeff_witnessP a c b k e, hka, hkc, hkb,
          Ne.symm hka, Ne.symm hkc, Ne.symm hkb]

/-- Sum of qth powers of the coefficient moduli (over the actual support). -/
def coefficientQSum (P : MvPolynomial ι ℂ) (q : ℝ) : ℝ :=
  ∑ d ∈ P.support, Real.rpow ‖P.coeff d‖ q

/-- For positive epsilon, the three coefficients contribute exactly
1 + 2 epsilon^q, for every real q. -/
theorem coefficient_q_sum (a c b : ι →₀ ℕ) (e q : ℝ) (he : 0 < e)
    (hac : a ≠ c) (hab : a ≠ b) (hcb : c ≠ b) :
    coefficientQSum (witnessP a c b e) q = 1 + 2 * Real.rpow e q := by
  have ha : a ∉ ({c, b} : Finset (ι →₀ ℕ)) := by simp [hac, hab]
  have hc : c ∉ ({b} : Finset (ι →₀ ℕ)) := by simp [hcb]
  unfold coefficientQSum
  rw [support_witnessP a c b e he.ne' hac hab hcb]
  rw [Finset.sum_insert ha, Finset.sum_insert hc, Finset.sum_singleton]
  rw [coeff_left a c b e hac hab, coeff_center a c b e hac (Ne.symm hcb),
    coeff_right a c b e hab hcb]
  simp only [norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos he,
    norm_one]
  change e^q + ((1:ℝ)^q + e^q) = 1 + 2*e^q
  rw [Real.one_rpow]
  ring

/-- Squared coefficient ℓ_q expression; for q > 0 it is the square of the
usual finite coefficient ℓ_q norm. -/
def coefficientNormSq (P : MvPolynomial ι ℂ) (q : ℝ) : ℝ :=
  Real.rpow (coefficientQSum P q) (2 / q)

theorem coefficientNormSq_witnessP (a c b : ι →₀ ℕ) (e q : ℝ) (he : 0 < e)
    (hac : a ≠ c) (hab : a ≠ b) (hcb : c ≠ b) :
    coefficientNormSq (witnessP a c b e) q =
      Real.rpow (1 + 2 * Real.rpow e q) (2 / q) := by
  unfold coefficientNormSq
  rw [coefficient_q_sum a c b e q he hac hab hcb]

/-- Package of algebraic consequences for any nontrivial midpoint in the
homogeneous degree-m slice. -/
theorem homogeneous_progression_data (a c b : ι →₀ ℕ) (e q : ℝ) (m : ℕ)
    (he : 0 < e) (hmid : ∀ i, a i + b i = c i + c i)
    (hbc : b ≠ c) (ha : a.degree = m) (hc : c.degree = m) (hb : b.degree = m) :
    (witnessP a c b e).IsHomogeneous m ∧
    (witnessP a c b e).support = {a, c, b} ∧
    delta c b ≠ 0 ∧
    coefficientNormSq (witnessP a c b e) q =
      Real.rpow (1 + 2 * Real.rpow e q) (2 / q) := by
  obtain ⟨hac, hab, hcb⟩ := progression_distinct a c b hmid hbc
  exact ⟨witnessP_homogeneous a c b e m ha hc hb,
    support_witnessP a c b e he.ne' hac hab hcb,
    delta_ne_zero c b hbc,
    coefficientNormSq_witnessP a c b e q he hac hab hcb⟩

end Coefficients

end BHProgressions.PolynomialBridge

#print axioms BHProgressions.PolynomialBridge.intExponent_right
#print axioms BHProgressions.PolynomialBridge.intExponent_left
#print axioms BHProgressions.PolynomialBridge.delta_ne_zero
#print axioms BHProgressions.PolynomialBridge.progression_distinct
#print axioms BHProgressions.PolynomialBridge.witnessP_homogeneous
#print axioms BHProgressions.PolynomialBridge.degree_eq_sum
#print axioms BHProgressions.PolynomialBridge.degree_midpoint
#print axioms BHProgressions.PolynomialBridge.witnessP_homogeneous_of_midpoint
#print axioms BHProgressions.PolynomialBridge.torusChar_nat
#print axioms BHProgressions.PolynomialBridge.eval_monomial_torus
#print axioms BHProgressions.PolynomialBridge.eval_witnessP_torus
#print axioms BHProgressions.PolynomialBridge.evalOnPolydisc_torus
#print axioms BHProgressions.PolynomialBridge.evalOnPolydisc_witness_torus
#print axioms BHProgressions.PolynomialBridge.coeff_witnessP
#print axioms BHProgressions.PolynomialBridge.coeff_center
#print axioms BHProgressions.PolynomialBridge.coeff_right
#print axioms BHProgressions.PolynomialBridge.coeff_left
#print axioms BHProgressions.PolynomialBridge.support_witnessP
#print axioms BHProgressions.PolynomialBridge.coefficient_q_sum
#print axioms BHProgressions.PolynomialBridge.coefficientNormSq_witnessP
#print axioms BHProgressions.PolynomialBridge.homogeneous_progression_data

end
