import BHProgressions.Grid
import BHProgressions.Fourier
import BHProgressions.ExposedPair
import BHProgressions.Separator

/-! Exact finite-grid Parseval and the exposed-pair estimate for
Pellegrino–Teixeira, arXiv:2610.36887. The grid is large enough that
every frequency of the squared polynomial and its exposed coefficient
is represented without aliasing. No Haar integration is required. -/

open scoped BigOperators

namespace BHProgressions.Parseval

abbrev Exponent (d : ℕ) := Fin d → ℤ
abbrev GridPoint (N d : ℕ) := Fin d → ZMod N

/-- Actual polynomial value on the discrete torus grid. -/
noncomputable def polynomial {N d : ℕ} [NeZero N]
    (S : Finset (Exponent d)) (a : Exponent d → ℂ) (x : GridPoint N d) : ℂ :=
  ∑ ν ∈ S, a ν * Grid.frequency ν x

/-- Evaluation on the full multiplicative torus, including fractional
negative exponents as integer powers in the circle group. -/
noncomputable def torusPolynomial {d : ℕ} (S : Finset (Exponent d))
    (a : Exponent d → ℂ) (z : Fin d → Circle) : ℂ :=
  ∑ ν ∈ S, a ν * ((∏ i : Fin d, (z i) ^ ν i : Circle) : ℂ)

theorem polynomial_is_torus_eval {N d : ℕ} [NeZero N]
    (S : Finset (Exponent d)) (a : Exponent d → ℂ) (x : GridPoint N d) :
    polynomial S a x = torusPolynomial S a (Grid.gridPoint x) := by
  unfold polynomial torusPolynomial
  apply Finset.sum_congr rfl
  intro ν hν
  rw [Grid.complex_monomial_eq]

noncomputable def energy {d : ℕ}
    (S : Finset (Exponent d)) (a : Exponent d → ℂ) : ℝ :=
  ∑ ν ∈ S, Complex.normSq (a ν)

noncomputable def weight (N d : ℕ) [NeZero N] (_ : GridPoint N d) : ℝ :=
  (Fintype.card (GridPoint N d) : ℝ)⁻¹

def Bounded {d : ℕ} (m : ℕ) (S : Finset (Exponent d)) : Prop :=
  ∀ ν ∈ S, ∀ i, 0 ≤ ν i ∧ ν i ≤ (m : ℤ)

theorem normSq_expansion {N d : ℕ} [NeZero N]
    (S : Finset (Exponent d)) (a : Exponent d → ℂ) (t : GridPoint N d) :
    (Complex.normSq (polynomial S a t) : ℂ) =
      ∑ ν ∈ S, ∑ μ ∈ S, a ν * star (a μ) *
        (Grid.frequency ν t * star (Grid.frequency μ t)) := by
  have h : (Complex.normSq (polynomial S a t) : ℂ) =
      polynomial S a t * star (polynomial S a t) :=
    (Complex.mul_conj _).symm
  rw [h]
  unfold polynomial
  rw [star_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro ν hν
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro μ hμ
  rw [star_mul]
  ring

theorem frequency_box {N d m : ℕ} (S : Finset (Exponent d))
    (hS : Bounded m S) (hN : 2 * (m : ℤ) < (N : ℤ))
    (ν μ δ : Exponent d) (hν : ν ∈ S) (hμ : μ ∈ S)
    (hδ : ∀ i, -(m : ℤ) ≤ δ i ∧ δ i ≤ (m : ℤ)) :
    ∀ i, -(N : ℤ) < (ν - μ - δ) i ∧ (ν - μ - δ) i < (N : ℤ) := by
  intro i
  have ha := hS ν hν i
  have hb := hS μ hμ i
  have hc := hδ i
  change -(N : ℤ) < ν i - μ i - δ i ∧ ν i - μ i - δ i < (N : ℤ)
  omega

/-- Exact integration of the square times a character on the finite grid,
computed as the coefficient autocorrelation. -/
theorem grid_autocorrelation {N d m : ℕ} [NeZero N]
    (S : Finset (Exponent d)) (a : Exponent d → ℂ)
    (hS : Bounded m S) (hN : 2 * (m : ℤ) < (N : ℤ))
    (δ : Exponent d)
    (hδ : ∀ i, -(m : ℤ) ≤ δ i ∧ δ i ≤ (m : ℤ)) :
    Fourier.avg Finset.univ (weight N d)
      (fun t => (Complex.normSq (polynomial S a t) : ℂ) * Grid.frequency (-δ) t) =
      ExposedPair.autocorrelation S a δ := by
  classical
  unfold ExposedPair.autocorrelation
  calc
    _ = Fourier.avg Finset.univ (weight N d) (fun t =>
        (∑ ν ∈ S, ∑ μ ∈ S, a ν * star (a μ) *
          (Grid.frequency ν t * star (Grid.frequency μ t))) * Grid.frequency (-δ) t) := by
      apply Fourier.avg_congr
      intro t ht
      rw [normSq_expansion]
    _ = _ := by
      apply Fourier.extract_pair_coefficient
      intro ν hν μ hμ
      exact Grid.uniform_weighted_extraction ν μ δ
        (frequency_box S hS hN ν μ δ hν hμ hδ)

theorem avg_energy_as_real {N d : ℕ} [NeZero N]
    (S : Finset (Exponent d)) (a : Exponent d → ℂ) :
    Fourier.avg Finset.univ (weight N d)
      (fun t => (Complex.normSq (polynomial S a t) : ℂ)) =
      ((∑ t : GridPoint N d, weight N d t * Complex.normSq (polynomial S a t) : ℝ) : ℂ) := by
  unfold Fourier.avg
  rw [Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro t ht
  rw [Complex.ofReal_mul]

/-- Parseval for the actual complex polynomial on the finite grid. -/
theorem grid_parseval {N d m : ℕ} [NeZero N]
    (S : Finset (Exponent d)) (a : Exponent d → ℂ)
    (hS : Bounded m S) (hN : 2 * (m : ℤ) < (N : ℤ)) :
    (∑ t : GridPoint N d, weight N d t * Complex.normSq (polynomial S a t)) =
      energy S a := by
  have hz : ∀ i : Fin d, -(m : ℤ) ≤ (0 : Exponent d) i ∧
      (0 : Exponent d) i ≤ (m : ℤ) := by
    intro i
    have hm : 0 ≤ (m : ℤ) := by positivity
    change -(m : ℤ) ≤ 0 ∧ 0 ≤ (m : ℤ)
    omega
  have h := grid_autocorrelation S a hS hN (0 : Exponent d) hz
  rw [ExposedPair.autocorrelation_zero] at h
  simp only [neg_zero, Grid.frequency_zero_apply, mul_one] at h
  rw [avg_energy_as_real] at h
  have hc : (∑ ν ∈ S, a ν * star (a ν)) = (energy S a : ℂ) := by
    unfold energy
    rw [Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro ν hν
    exact Complex.mul_conj (a ν)
  rw [hc] at h
  exact_mod_cast h

theorem zero_average_neg_difference {N d m : ℕ} [NeZero N]
    (δ : Exponent d) (hδ : δ ≠ 0)
    (hbound : ∀ i, -(m : ℤ) ≤ δ i ∧ δ i ≤ (m : ℤ))
    (hN : 2 * (m : ℤ) < (N : ℤ)) :
    Fourier.avg Finset.univ (weight N d) (fun t => Grid.frequency (-δ) t) = 0 := by
  have hn : -δ ≠ 0 := neg_ne_zero.mpr hδ
  have hb : ∀ i, -(N : ℤ) < (-δ) i ∧ (-δ) i < (N : ℤ) := by
    intro i
    have hd := hbound i
    have hm : 0 ≤ (m : ℤ) := by positivity
    change -(N : ℤ) < -(δ i) ∧ -(δ i) < (N : ℤ)
    omega
  unfold Fourier.avg weight
  rw [← Finset.mul_sum, Grid.grid_orthogonality (-δ) hn hb, mul_zero]

/-- The coefficient of the actual squared polynomial at the exposed
difference yields its product, and positivity of the deficit bounds it
by the difference between B and the Parseval energy. The selected pair
depends only on the bounded support. -/
theorem exposed_pair_grid {N d m : ℕ} [NeZero N]
    (S : Finset (Exponent d))
    (hS : Bounded m S) (hc : 1 < S.card)
    (hN : 2 * (m : ℤ) < (N : ℤ)) :
    ∃ lo ∈ S, ∃ hi ∈ S, lo ≠ hi ∧
      ∀ (a : Exponent d → ℂ) (B : ℝ),
        (∀ t : GridPoint N d, Complex.normSq (polynomial S a t) ≤ B) →
        energy S a + ‖a hi * star (a lo)‖ ≤ B := by
  obtain ⟨lo, hlo, hi, hhi, hne, hu⟩ :=
    Separator.exists_unique_extreme_difference_of_card m S hS hc
  let δ : Exponent d := hi - lo
  have hδ0 : δ ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  have hδ : ∀ i, -(m : ℤ) ≤ δ i ∧ δ i ≤ (m : ℤ) := by
    intro i
    have ha := hS hi hhi i
    have hb := hS lo hlo i
    change -(m : ℤ) ≤ hi i - lo i ∧ hi i - lo i ≤ (m : ℤ)
    omega
  have hzero := zero_average_neg_difference (N := N) δ hδ0 hδ hN
  refine ⟨lo, hlo, hi, hhi, hne, ?_⟩
  intro a B hB
  have hcoeff := grid_autocorrelation S a hS hN δ hδ
  change Fourier.avg Finset.univ (weight N d)
      (fun t => (Complex.normSq (polynomial S a t) : ℂ) * Grid.frequency (-δ) t) =
        ExposedPair.autocorrelation S a (hi - lo) at hcoeff
  rw [ExposedPair.autocorrelation_unique_pair S a lo hi hlo hhi hu] at hcoeff
  have hw : ∀ t ∈ (Finset.univ : Finset (GridPoint N d)), 0 ≤ weight N d t := by
    intro t ht
    unfold weight
    positivity
  have hunit : ∀ t ∈ (Finset.univ : Finset (GridPoint N d)), ‖Grid.frequency (-δ) t‖ = 1 :=
    fun t ht => Grid.frequency_norm (-δ) t
  have hn : (∑ t : GridPoint N d, weight N d t) = 1 :=
    Grid.uniform_weight_sum_one
  have hh := Fourier.exposed_pair_finite Finset.univ (weight N d)
    (fun t => Complex.normSq (polynomial S a t)) B (fun t => Grid.frequency (-δ) t)
    (a hi * star (a lo)) hw (fun t ht => hB t) hunit hn hzero hcoeff
  rw [grid_parseval S a hS hN] at hh
  exact hh

/-- Full torus form of the exposed-pair inequality. Choose the actual
grid modulus N = 2*m+1, so no unfulfilled grid hypothesis remains. -/
theorem exposed_pair_torus {d m : ℕ}
    (S : Finset (Exponent d))
    (hS : Bounded m S) (hc : 1 < S.card) :
    ∃ lo ∈ S, ∃ hi ∈ S, lo ≠ hi ∧
      ∀ (a : Exponent d → ℂ) (B : ℝ),
        (∀ z : Fin d → Circle, Complex.normSq (torusPolynomial S a z) ≤ B) →
        energy S a + ‖a hi * star (a lo)‖ ≤ B := by
  let N : ℕ := 2 * m + 1
  letI : NeZero N := ⟨by dsimp [N]; omega⟩
  have hN : 2 * (m : ℤ) < (N : ℤ) := by
    exact_mod_cast (show 2*m < N by dsimp [N]; omega)
  obtain ⟨lo, hlo, hi, hhi, hne, h⟩ := exposed_pair_grid S hS hc hN
  refine ⟨lo, hlo, hi, hhi, hne, ?_⟩
  intro a B hB
  apply h a B
  intro t
  rw [polynomial_is_torus_eval]
  exact hB (Grid.gridPoint t)

/-- In particular the coefficient energy is bounded by any squared
supremum bound on the full torus, including supports of cardinality one. -/
theorem energy_le_torus_bound {d m : ℕ} (S : Finset (Exponent d))
    (a : Exponent d → ℂ) (hS : Bounded m S) (B : ℝ)
    (hB : ∀ z : Fin d → Circle, Complex.normSq (torusPolynomial S a z) ≤ B) :
    energy S a ≤ B := by
  let N : ℕ := 2 * m + 1
  letI : NeZero N := ⟨by dsimp [N]; omega⟩
  have hN : 2 * (m : ℤ) < (N : ℤ) := by
    exact_mod_cast (show 2*m < N by dsimp [N]; omega)
  rw [← grid_parseval S a hS hN]
  calc
    _ ≤ ∑ t : GridPoint N d, weight N d t * B := by
      apply Finset.sum_le_sum
      intro t ht
      apply mul_le_mul_of_nonneg_left
      · rw [polynomial_is_torus_eval]
        exact hB (Grid.gridPoint t)
      · unfold weight
        positivity
    _ = B := by
      rw [← Finset.sum_mul]
      have h : (∑ t : GridPoint N d, weight N d t) = 1 :=
        Grid.uniform_weight_sum_one
      rw [h, one_mul]

end BHProgressions.Parseval

#print axioms BHProgressions.Parseval.polynomial_is_torus_eval
#print axioms BHProgressions.Parseval.normSq_expansion
#print axioms BHProgressions.Parseval.frequency_box
#print axioms BHProgressions.Parseval.grid_autocorrelation
#print axioms BHProgressions.Parseval.avg_energy_as_real
#print axioms BHProgressions.Parseval.grid_parseval
#print axioms BHProgressions.Parseval.zero_average_neg_difference
#print axioms BHProgressions.Parseval.exposed_pair_grid
#print axioms BHProgressions.Parseval.exposed_pair_torus
#print axioms BHProgressions.Parseval.energy_le_torus_bound
