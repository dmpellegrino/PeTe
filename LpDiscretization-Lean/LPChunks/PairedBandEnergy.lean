import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace PTPaired

/-- Consecutive resolution errors add, with the earlier tolerance
equal to twice the later tolerance. -/
theorem paired_point_error (z x y tau t : ℝ)
    (hx : |x-z| ≤ tau*t) (hy : |y-z| ≤ 2*tau*t) :
    |x-y| ≤ 3*tau*t := by
  have he : x-y = (x-z)-(y-z) := by ring
  rw [he]
  have h := abs_sub_le (x-z) (0 : ℝ) (y-z)
  simp only [sub_zero, zero_sub, abs_neg] at h
  linarith only [h, hx, hy]

/-- Transfer the consecutive-resolution estimate through a scalar
band with a specified Lipschitz bound. -/
theorem paired_band_error (f : ℝ → ℝ) (z x y tau t L : ℝ)
    (hL : 0 ≤ L) (hLip : |f x-f y| ≤ L*|x-y|)
    (hx : |x-z| ≤ tau*t) (hy : |y-z| ≤ 2*tau*t) :
    |f x-f y| ≤ 3*L*tau*t := by
  calc
    _ ≤ L*|x-y| := hLip
    _ ≤ L*(3*tau*t) := mul_le_mul_of_nonneg_left (paired_point_error z x y tau t hx hy) hL
    _ = _ := by ring

/-- A band supported on S with uniform amplitude A has squared
energy bounded by its support cardinality times A squared. -/
theorem band_energy_bound {I : Type*} [Fintype I] [DecidableEq I]
    (b : I → ℝ) (S : Finset I) (A : ℝ) (hA : 0 ≤ A)
    (hs : ∀ i ∉ S, b i = 0) (hb : ∀ i ∈ S, |b i| ≤ A) :
    (∑ i, (b i)^2) ≤ (S.card : ℝ)*A^2 := by
  have he : (∑ i ∈ S, (b i)^2) = ∑ i : I, (b i)^2 := by
    apply Finset.sum_subset (Finset.subset_univ S)
    intro i _ hi
    simp [hs i hi]
  rw [← he]
  calc
    _ ≤ ∑ _i ∈ S, A^2 := by
      apply Finset.sum_le_sum
      intro i hi
      have h := hb i hi
      have hp := mul_nonneg (sub_nonneg.mpr h) (add_nonneg hA (abs_nonneg (b i)))
      rw [← sq_abs (b i)]
      nlinarith only [hp]
    _ = _ := by simp

/-- Multiply a bound on the number of active coordinates by the
squared amplitude, as in (5.2). -/
theorem band_energy_from_count {I : Type*} [Fintype I] [DecidableEq I]
    (b : I → ℝ) (S : Finset I) (A C : ℝ) (hA : 0 ≤ A)
    (hs : ∀ i ∉ S, b i = 0) (hb : ∀ i ∈ S, |b i| ≤ A)
    (hc : (S.card : ℝ) ≤ C) :
    (∑ i, (b i)^2) ≤ C*A^2 :=
  (band_energy_bound b S A hA hs hb).trans
    (mul_le_mul_of_nonneg_right hc (sq_nonneg A))

/-- Summation of consecutive band differences with the first band
measured from zero. -/
theorem paired_telescoping (f : ℕ → ℝ) (n : ℕ) :
    f 0 + (∑ k ∈ Finset.range n, (f (k+1)-f k)) = f n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    linarith only [ih]

#print axioms paired_point_error
#print axioms paired_band_error
#print axioms band_energy_bound
#print axioms band_energy_from_count
#print axioms paired_telescoping

end PTPaired

