import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Finset.Max
import Mathlib.Tactic

/-!
# Scalar deletion and mass estimates for the concentration lemma

Pellegrino–Teixeira, arXiv:2610.36887 (Lemma concentration).
The scalar hypotheses below are the ones obtained in that lemma
from Parseval, the exposed-pair bound and the triangle inequality.
Their analytic derivation for polynomials is a separate task.

The recurrence is expressed with iterated square roots, so its bound
does not depend on real exponent notation. The conversion to
`Δ ^ (2 ^ (-k))` can be made separately.
-/

open scoped BigOperators

namespace BHProgressions.Concentration

/-- If one coefficient is deleted, the scalar estimates in the
concentration argument imply the next deficit bound. -/
theorem deletion_deficit (N d d' q c : ℝ)
    (hd : 0 ≤ d) (hdN : d ≤ N)
    (hq : 0 ≤ q) (hqN : q ≤ Real.sqrt N)
    (hc : c ^ 2 ≤ d)
    (hdel : d' ≤ d + 2 * q * |c| + 2 * c ^ 2) :
    d' ≤ 5 * Real.sqrt N * Real.sqrt d := by
  have hcs : |c| ≤ Real.sqrt d := by
    simpa only [Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt hc
  have hds : Real.sqrt d ≤ Real.sqrt N := Real.sqrt_le_sqrt hdN
  have h1 : d ≤ Real.sqrt N * Real.sqrt d := by
    calc
      d = Real.sqrt d * Real.sqrt d := by
        nlinarith [Real.sq_sqrt hd]
      _ ≤ Real.sqrt N * Real.sqrt d :=
        mul_le_mul_of_nonneg_right hds (Real.sqrt_nonneg d)
  have h2 : q * |c| ≤ Real.sqrt N * Real.sqrt d := by
    calc
      q * |c| ≤ q * Real.sqrt d :=
        mul_le_mul_of_nonneg_left hcs hq
      _ ≤ Real.sqrt N * Real.sqrt d :=
        mul_le_mul_of_nonneg_right hqN (Real.sqrt_nonneg d)
  calc
    d' ≤ d + 2 * q * |c| + 2 * c ^ 2 := hdel
    _ ≤ 3 * d + 2 * (q * |c|) := by nlinarith
    _ ≤ 5 * Real.sqrt N * Real.sqrt d := by nlinarith

/-- Iterating the nonnegative square root k times. -/
noncomputable def rootIter (δ : ℝ) : ℕ → ℝ
  | 0 => δ
  | k + 1 => Real.sqrt (rootIter δ k)

theorem rootIter_nonneg (δ : ℝ) (hδ : 0 ≤ δ) (k : ℕ) :
    0 ≤ rootIter δ k := by
  cases k with
  | zero => exact hδ
  | succ k => exact Real.sqrt_nonneg (rootIter δ k)

theorem rootIter_le_one (δ : ℝ) (hδ : δ ≤ 1) (k : ℕ) :
    rootIter δ k ≤ 1 := by
  induction k with
  | zero => exact hδ
  | succ k ih =>
    change Real.sqrt (rootIter δ k) ≤ 1
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt ih

/-- For a number in [0,1], taking further square roots only increases it. -/
theorem rootIter_monotone (δ : ℝ) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    Monotone (rootIter δ) := by
  apply monotone_nat_of_le_succ
  intro k
  change rootIter δ k ≤ Real.sqrt (rootIter δ k)
  have h0 := rootIter_nonneg δ hδ k
  have h1 := rootIter_le_one δ hδ1 k
  have hsq : rootIter δ k ^ 2 ≤ rootIter δ k := by
    nlinarith [mul_nonneg h0 (sub_nonneg.mpr h1)]
  calc
    rootIter δ k = Real.sqrt (rootIter δ k ^ 2) := by
      rw [Real.sqrt_sq_eq_abs, abs_of_nonneg h0]
    _ ≤ Real.sqrt (rootIter δ k) := Real.sqrt_le_sqrt hsq

/-- Iteration of d_{k+1} ≤ A √d_k gives d_k ≤ A² times the k-fold
square root of the initial deficit, for A ≥ 1.
For the concentration lemma take A = 5 √N. -/
theorem iterate_deficit_bound (A δ : ℝ) (d : ℕ → ℝ)
    (hA : 1 ≤ A) (hδ : 0 ≤ δ) (hinit : d 0 ≤ δ)
    (hstep : ∀ k, d (k + 1) ≤ A * Real.sqrt (d k)) :
    ∀ k, d k ≤ A ^ 2 * rootIter δ k := by
  intro k
  induction k with
  | zero =>
    change d 0 ≤ A ^ 2 * δ
    have hA2 : 1 ≤ A ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hA) (show 0 ≤ A + 1 by linarith)]
    calc
      d 0 ≤ δ := hinit
      _ = 1 * δ := by ring
      _ ≤ A ^ 2 * δ := mul_le_mul_of_nonneg_right hA2 hδ
  | succ k ih =>
    change d (k + 1) ≤ A ^ 2 * Real.sqrt (rootIter δ k)
    have hA0 : 0 ≤ A := by linarith
    have hnon : 0 ≤ A * Real.sqrt (rootIter δ k) :=
      mul_nonneg hA0 (Real.sqrt_nonneg _)
    have heq : (A * Real.sqrt (rootIter δ k)) ^ 2 =
        A ^ 2 * rootIter δ k := by
      rw [mul_pow, Real.sq_sqrt (rootIter_nonneg δ hδ k)]
    have hle : d k ≤ (A * Real.sqrt (rootIter δ k)) ^ 2 := by
      rw [heq]
      exact ih
    have hsqrt : Real.sqrt (d k) ≤ A * Real.sqrt (rootIter δ k) := by
      simpa only [Real.sqrt_sq_eq_abs, abs_of_nonneg hnon] using Real.sqrt_le_sqrt hle
    calc
      d (k + 1) ≤ A * Real.sqrt (d k) := hstep k
      _ ≤ A * (A * Real.sqrt (rootIter δ k)) :=
        mul_le_mul_of_nonneg_left hsqrt hA0
      _ = A ^ 2 * Real.sqrt (rootIter δ k) := by ring

/-- Summing the squared masses deleted during K+1 iterations gives
an upper bound using the largest of the iterated square roots. -/
theorem deletion_mass_bound (A δ : ℝ) (d removed : ℕ → ℝ) (K : ℕ)
    (hA : 1 ≤ A) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hinit : d 0 ≤ δ)
    (hstep : ∀ k, d (k + 1) ≤ A * Real.sqrt (d k))
    (hremoved : ∀ k ∈ Finset.range (K + 1), removed k ≤ d k) :
    (∑ k ∈ Finset.range (K + 1), removed k) ≤
      ((K + 1 : ℕ) : ℝ) * (A ^ 2 * rootIter δ K) := by
  calc
    (∑ k ∈ Finset.range (K + 1), removed k) ≤
        ∑ k ∈ Finset.range (K + 1), A ^ 2 * rootIter δ K := by
      apply Finset.sum_le_sum
      intro k hk
      have hk' : k ≤ K := by
        have hkr := Finset.mem_range.mp hk
        omega
      have hdk := iterate_deficit_bound A δ d hA hδ hinit hstep k
      calc
        removed k ≤ d k := hremoved k hk
        _ ≤ A ^ 2 * rootIter δ k := hdk
        _ ≤ A ^ 2 * rootIter δ K :=
          mul_le_mul_of_nonneg_left (rootIter_monotone δ hδ hδ1 hk') (sq_nonneg A)
    _ = ((K + 1 : ℕ) : ℝ) * (A ^ 2 * rootIter δ K) := by
      simp [nsmul_eq_mul]

/-- The scalar form of the concentration estimate in the manuscript.
N≥2, N−1 coefficients are removed, and the final root is the
(N−2)-fold square root of the initial deficit. -/
theorem concentration_mass (N : ℕ) (δ : ℝ) (d removed : ℕ → ℝ)
    (hN : 2 ≤ N) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hinit : d 0 ≤ δ)
    (hstep : ∀ k, d (k + 1) ≤ 5 * Real.sqrt (N : ℝ) * Real.sqrt (d k))
    (hremoved : ∀ k ∈ Finset.range (N - 1), removed k ≤ d k)
    (largest : ℝ)
    (hfinal : 1 - (∑ k ∈ Finset.range (N - 1), removed k) ≤ largest) :
    1 - largest ≤ 25 * (N : ℝ) * ((N - 1 : ℕ) : ℝ) *
      rootIter δ (N - 2) := by
  have hNr : 0 ≤ (N : ℝ) := by positivity
  have hN1n : 1 ≤ N := by omega
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1n
  have hsqrt : (1 : ℝ) ≤ Real.sqrt (N : ℝ) := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hN1
  have hA : 1 ≤ (5 * Real.sqrt (N : ℝ)) := by linarith
  have hcount : N - 2 + 1 = N - 1 := by omega
  have hrem : ∀ k ∈ Finset.range (N - 2 + 1), removed k ≤ d k := by
    simpa only [hcount] using hremoved
  have hmass := deletion_mass_bound (5 * Real.sqrt (N : ℝ)) δ d removed
    (N - 2) hA hδ hδ1 hinit hstep hrem
  rw [hcount] at hmass
  have hAsq : (5 * Real.sqrt (N : ℝ)) ^ 2 = 25 * (N : ℝ) := by
    rw [mul_pow, Real.sq_sqrt hNr]
    ring
  rw [hAsq] at hmass
  calc
    1 - largest ≤ ∑ k ∈ Finset.range (N - 1), removed k := by linarith
    _ ≤ ((N - 1 : ℕ) : ℝ) * (25 * (N : ℝ) * rootIter δ (N - 2)) := hmass
    _ = 25 * (N : ℝ) * ((N - 1 : ℕ) : ℝ) * rootIter δ (N - 2) := by ring

/-- Iterated square roots agree with the real power used in the
manuscript, with exponent (1/2)^k. -/
theorem rootIter_eq_rpow (δ : ℝ) (hδ : 0 ≤ δ) (k : ℕ) :
    rootIter δ k = Real.rpow δ ((1/2 : ℝ) ^ k) := by
  induction k with
  | zero => simp [rootIter]
  | succ k ih =>
    change Real.sqrt (rootIter δ k) = Real.rpow δ ((1/2 : ℝ) ^ (k + 1))
    rw [ih, Real.sqrt_eq_rpow]
    change (δ ^ ((1/2 : ℝ)^k)) ^ (1/2 : ℝ) = δ ^ ((1/2 : ℝ)^(k+1))
    rw [← Real.rpow_mul hδ, pow_succ]

/-- The same concentration estimate written with the power (1/2)^(N−2). -/
theorem concentration_mass_rpow (N : ℕ) (δ : ℝ) (d removed : ℕ → ℝ)
    (hN : 2 ≤ N) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hinit : d 0 ≤ δ)
    (hstep : ∀ k, d (k + 1) ≤ 5 * Real.sqrt (N : ℝ) * Real.sqrt (d k))
    (hremoved : ∀ k ∈ Finset.range (N - 1), removed k ≤ d k)
    (largest : ℝ)
    (hfinal : 1 - (∑ k ∈ Finset.range (N - 1), removed k) ≤ largest) :
    1 - largest ≤ 25 * (N : ℝ) * ((N - 1 : ℕ) : ℝ) *
      Real.rpow δ ((1/2 : ℝ) ^ (N - 2)) := by
  rw [← rootIter_eq_rpow δ hδ (N - 2)]
  exact concentration_mass N δ d removed hN hδ hδ1 hinit hstep hremoved largest hfinal

end BHProgressions.Concentration

#print axioms BHProgressions.Concentration.deletion_deficit
#print axioms BHProgressions.Concentration.rootIter_nonneg
#print axioms BHProgressions.Concentration.rootIter_le_one
#print axioms BHProgressions.Concentration.rootIter_monotone
#print axioms BHProgressions.Concentration.iterate_deficit_bound
#print axioms BHProgressions.Concentration.deletion_mass_bound
#print axioms BHProgressions.Concentration.concentration_mass
#print axioms BHProgressions.Concentration.rootIter_eq_rpow
#print axioms BHProgressions.Concentration.concentration_mass_rpow
