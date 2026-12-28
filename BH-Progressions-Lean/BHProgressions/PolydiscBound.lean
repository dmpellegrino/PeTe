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
# Elementary polydisc bound for the progression witness

The identity AB = C² permits A = x², B = y², C = xy. A two-coordinate
complex Cauchy–Schwarz estimate then bounds C + e B − e A on the
closed polydisc. No maximum-modulus principle is needed.

The final theorem uses the actual MvPolynomial witness and natural
finite-support exponent vectors, with the same definition as the
polynomial bridge module. This standalone copy is for isolated CI.
-/

noncomputable section

open scoped BigOperators ComplexConjugate

namespace BHProgressions.PolydiscBound

/-- A complex square root exists by taking the principal half-power. -/
private theorem exists_square_root (A : ℂ) : ∃ x : ℂ, x^2 = A := by
  refine ⟨A^(1/2:ℂ), ?_⟩
  calc
    (A^(1/2:ℂ))^2 = A^((2:ℂ)*(1/2:ℂ)) := by
      simpa only [Nat.cast_ofNat] using (Complex.cpow_nat_mul A 2 (1/2:ℂ)).symm
    _ = A := by
      rw [show (2:ℂ)*(1/2:ℂ)=1 by norm_num, Complex.cpow_one]

/-- Compatible square roots of three complex numbers satisfying AB = C². -/
theorem square_factors (A B C : ℂ) (h : A * B = C^2) :
    ∃ x y : ℂ, x^2 = A ∧ y^2 = B ∧ x * y = C := by
  obtain ⟨x, hx⟩ := exists_square_root A
  by_cases hx0 : x = 0
  · have hA : A = 0 := by
      rw [← hx, hx0]
      norm_num
    have hC2 : C^2 = 0 := by rw [← h, hA, zero_mul]
    have hC : C = 0 := by
      by_contra hc
      exact (pow_ne_zero 2 hc) hC2
    obtain ⟨y, hy⟩ := exists_square_root B
    refine ⟨x, y, hx, hy, ?_⟩
    rw [hx0, hC, zero_mul]
  · have hA : A ≠ 0 := by
      rw [← hx]
      exact pow_ne_zero 2 hx0
    refine ⟨x, C / x, hx, ?_, ?_⟩
    · rw [div_pow, ← h, hx]
      field_simp [hA]
    · field_simp [hx0]

/-- Complex Lagrange identity for the two-coordinate bilinear form. -/
theorem pair_lagrange (x y u v : ℂ) :
    Complex.normSq (x*u + y*v) +
      Complex.normSq (x * conj v - y * conj u) =
      (Complex.normSq x + Complex.normSq y) *
        (Complex.normSq u + Complex.normSq v) := by
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.conj_re, Complex.conj_im]
  ring

/-- Two-coordinate complex Cauchy–Schwarz, in squared-modulus form. -/
theorem pair_cauchy_schwarz (x y u v : ℂ) :
    Complex.normSq (x*u + y*v) ≤
      (Complex.normSq x + Complex.normSq y) *
        (Complex.normSq u + Complex.normSq v) := by
  have h := pair_lagrange x y u v
  have hn := Complex.normSq_nonneg (x * conj v - y * conj u)
  linarith

/-- Cross terms cancel in the coefficient vectors (y/2 − e x, x/2 + e y). -/
theorem rotation_normSq (x y : ℂ) (e : ℝ) :
    Complex.normSq (((1/2 : ℝ) : ℂ)*y - (e : ℂ)*x) +
      Complex.normSq (((1/2 : ℝ) : ℂ)*x + (e : ℂ)*y) =
      (1/4 + e^2) * (Complex.normSq x + Complex.normSq y) := by
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- The desired three-term estimate for arbitrary square factors in the unit disc. -/
theorem square_factor_bound (x y : ℂ) (e : ℝ)
    (hx : Complex.normSq x ≤ 1) (hy : Complex.normSq y ≤ 1) :
    Complex.normSq (x*y + (e : ℂ)*y^2 - (e : ℂ)*x^2) ≤ 1 + 4*e^2 := by
  let u : ℂ := ((1/2 : ℝ) : ℂ)*y - (e : ℂ)*x
  let v : ℂ := ((1/2 : ℝ) : ℂ)*x + (e : ℂ)*y
  have hfactor : x*y + (e : ℂ)*y^2 - (e : ℂ)*x^2 = x*u + y*v := by
    dsimp [u, v]
    simp only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
    ring
  have hrotation : Complex.normSq u + Complex.normSq v =
      (1/4 + e^2) * (Complex.normSq x + Complex.normSq y) :=
    rotation_normSq x y e
  have hs : Complex.normSq x + Complex.normSq y ≤ 2 := by linarith
  have hs0 : 0 ≤ Complex.normSq x + Complex.normSq y :=
    add_nonneg (Complex.normSq_nonneg x) (Complex.normSq_nonneg y)
  have hsSq : (Complex.normSq x + Complex.normSq y)^2 ≤ 4 := by
    have ht := mul_nonneg (sub_nonneg.mpr hs)
      (show 0 ≤ 2 + (Complex.normSq x + Complex.normSq y) by linarith)
    nlinarith
  have he : 0 ≤ (1/4 : ℝ) + e^2 := by positivity
  rw [hfactor]
  calc
    Complex.normSq (x*u + y*v) ≤
        (Complex.normSq x + Complex.normSq y) *
          (Complex.normSq u + Complex.normSq v) :=
      pair_cauchy_schwarz x y u v
    _ = (1/4 + e^2) * (Complex.normSq x + Complex.normSq y)^2 := by
      rw [hrotation]
      ring
    _ ≤ (1/4 + e^2) * 4 := mul_le_mul_of_nonneg_left hsSq he
    _ = 1 + 4*e^2 := by ring

/-- A square root of a complex number with squared modulus at most one
also has squared modulus at most one. -/
theorem root_normSq_le_one (x A : ℂ) (hx : x^2 = A)
    (hA : Complex.normSq A ≤ 1) :
    Complex.normSq x ≤ 1 := by
  rw [← hx, pow_two, Complex.normSq_mul] at hA
  by_contra! h
  have ht := mul_pos (sub_pos.mpr h)
    (show 0 < Complex.normSq x + 1 by linarith)
  nlinarith

/-- The polydisc estimate only needs AB = C² and the unit bounds on A and B. -/
theorem midpoint_bound_normSq (A B C : ℂ) (e : ℝ)
    (h : A * B = C^2) (hA : Complex.normSq A ≤ 1)
    (hB : Complex.normSq B ≤ 1) :
    Complex.normSq (C + (e : ℂ)*B - (e : ℂ)*A) ≤ 1 + 4*e^2 := by
  obtain ⟨x, y, hx, hy, hxy⟩ := square_factors A B C h
  have hx1 := root_normSq_le_one x A hx hA
  have hy1 := root_normSq_le_one y B hy hB
  calc
    Complex.normSq (C + (e : ℂ)*B - (e : ℂ)*A) =
        Complex.normSq (x*y + (e : ℂ)*y^2 - (e : ℂ)*x^2) := by
      rw [hxy, hx, hy]
    _ ≤ 1 + 4*e^2 := square_factor_bound x y e hx1 hy1

/-- Conversion from the unit-disc norm constraint to its squared form. -/
theorem normSq_le_one_of_norm_le_one (w : ℂ) (h : ‖w‖ ≤ 1) :
    Complex.normSq w ≤ 1 := by
  rw [Complex.normSq_eq_norm_sq]
  have hn := norm_nonneg w
  have ht := mul_nonneg (sub_nonneg.mpr h)
    (show 0 ≤ 1 + ‖w‖ by linarith)
  nlinarith

theorem midpoint_bound (A B C : ℂ) (e : ℝ)
    (h : A * B = C^2) (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1) :
    Complex.normSq (C + (e : ℂ)*B - (e : ℂ)*A) ≤ 1 + 4*e^2 :=
  midpoint_bound_normSq A B C e h
    (normSq_le_one_of_norm_le_one A hA) (normSq_le_one_of_norm_le_one B hB)

section Polynomial

variable {ι : Type*} [Fintype ι]

/-- Ordinary monomial evaluation with nonnegative integer exponents.
Well-defined everywhere, including zero coordinates. -/
def monomialValue (a : ι →₀ ℕ) (z : ι → ℂ) : ℂ :=
  ∏ i, z i ^ a i

/-- The midpoint condition implies the identity AB = C² at every point
of the closed polydisc (and indeed every point of ℂ^ι). -/
theorem monomial_midpoint (a c b : ι →₀ ℕ)
    (hmid : ∀ i, a i + b i = c i + c i) (z : ι → ℂ) :
    monomialValue a z * monomialValue b z = monomialValue c z ^ 2 := by
  unfold monomialValue
  rw [pow_two, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [← pow_add, ← pow_add, hmid i]

/-- A nonnegative power of a unit-disc value has norm at most one. -/
theorem norm_pow_le_one (w : ℂ) (hw : ‖w‖ ≤ 1) (n : ℕ) :
    ‖w^n‖ ≤ 1 := by
  rw [norm_pow]
  induction n with
  | zero => norm_num
  | succ k hk =>
    rw [pow_succ]
    calc
      ‖w‖^k * ‖w‖ ≤ (1 : ℝ) * 1 :=
        mul_le_mul hk hw (norm_nonneg w) (by norm_num)
      _ = 1 := by norm_num

theorem monomial_norm_le_one (a : ι →₀ ℕ) (z : ι → ℂ)
    (hz : ∀ i, ‖z i‖ ≤ 1) : ‖monomialValue a z‖ ≤ 1 := by
  unfold monomialValue
  rw [norm_prod]
  exact Finset.prod_le_one (fun i _ => norm_nonneg _) (fun i _ =>
    norm_pow_le_one (z i) (hz i) (a i))

theorem progression_monomial_bound (a c b : ι →₀ ℕ) (e : ℝ)
    (hmid : ∀ i, a i + b i = c i + c i) (z : ι → ℂ)
    (hz : ∀ i, ‖z i‖ ≤ 1) :
    Complex.normSq (monomialValue c z + (e : ℂ)*monomialValue b z -
      (e : ℂ)*monomialValue a z) ≤ 1 + 4*e^2 :=
  midpoint_bound (monomialValue a z) (monomialValue b z) (monomialValue c z) e
    (monomial_midpoint a c b hmid z)
    (monomial_norm_le_one a z hz) (monomial_norm_le_one b z hz)

/-- Same three-term MvPolynomial as in the independent polynomial bridge. -/
def witnessP (a c b : ι →₀ ℕ) (e : ℝ) : MvPolynomial ι ℂ :=
  MvPolynomial.monomial c 1 +
    MvPolynomial.monomial b (e : ℂ) +
    MvPolynomial.monomial a (-(e : ℂ))

theorem eval_monomial_product (a : ι →₀ ℕ) (r : ℂ) (z : ι → ℂ) :
    MvPolynomial.eval z (MvPolynomial.monomial a r) =
      r * monomialValue a z := by
  unfold monomialValue
  rw [MvPolynomial.eval_monomial,
    Finsupp.prod_fintype a (fun i n => z i ^ n) (fun _ => pow_zero _)]

/-- Elementary bound on the actual three-term polynomial throughout the
closed unit polydisc, not just its distinguished boundary. Combined with
the earlier torus attainment theorem, it gives the sharp polydisc maximum. -/
theorem witnessP_polydisc_bound (a c b : ι →₀ ℕ) (e : ℝ)
    (hmid : ∀ i, a i + b i = c i + c i) (z : ι → ℂ)
    (hz : ∀ i, ‖z i‖ ≤ 1) :
    Complex.normSq (MvPolynomial.eval z (witnessP a c b e)) ≤ 1 + 4*e^2 := by
  simpa only [witnessP, MvPolynomial.eval_add, eval_monomial_product, one_mul,
    neg_mul, sub_eq_add_neg] using progression_monomial_bound a c b e hmid z hz

end Polynomial

end BHProgressions.PolydiscBound

#print axioms BHProgressions.PolydiscBound.square_factors
#print axioms BHProgressions.PolydiscBound.pair_lagrange
#print axioms BHProgressions.PolydiscBound.pair_cauchy_schwarz
#print axioms BHProgressions.PolydiscBound.rotation_normSq
#print axioms BHProgressions.PolydiscBound.square_factor_bound
#print axioms BHProgressions.PolydiscBound.root_normSq_le_one
#print axioms BHProgressions.PolydiscBound.midpoint_bound_normSq
#print axioms BHProgressions.PolydiscBound.normSq_le_one_of_norm_le_one
#print axioms BHProgressions.PolydiscBound.midpoint_bound
#print axioms BHProgressions.PolydiscBound.monomial_midpoint
#print axioms BHProgressions.PolydiscBound.norm_pow_le_one
#print axioms BHProgressions.PolydiscBound.monomial_norm_le_one
#print axioms BHProgressions.PolydiscBound.progression_monomial_bound
#print axioms BHProgressions.PolydiscBound.eval_monomial_product
#print axioms BHProgressions.PolydiscBound.witnessP_polydisc_bound

end
