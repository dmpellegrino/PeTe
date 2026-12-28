import BHProgressions.Blaschke

/-!
# Concrete tensor Taylor boxes and their geometric mass

Finite products of actual Taylor truncations, exact coefficient expansion,
convergence on the polydisc, and exact finite geometric moments.  No series
identity on a multivariate index set or probability independence is assumed.
-/

noncomputable section

open scoped BigOperators Topology
open Filter

namespace BHProgressions.Blaschke

local instance (ι : Type*) : DecidableEq ι := Classical.decEq ι

variable {ι : Type*} [Fintype ι]

/-- All exponents in a finite Cartesian Taylor box. -/
def taylorBox (ι : Type*) [Fintype ι] (M : ℕ) : Finset (ι → ℕ) :=
  Fintype.piFinset (fun _ : ι => Finset.range M)

theorem mem_taylorBox {α : ι → ℕ} {M : ℕ} :
    α ∈ taylorBox ι M ↔ ∀ i, α i < M := by
  simp [taylorBox, Fintype.mem_piFinset]

theorem taylorBox_mono {M L : ℕ} (h : M ≤ L) :
    taylorBox ι M ⊆ taylorBox ι L := by
  intro α hα
  rw [mem_taylorBox] at hα ⊢
  exact fun i => lt_of_lt_of_le (hα i) h

/-- Evaluation of a genuine multivariate monomial. -/
def tensorMonomial (α : ι → ℕ) (z : ι → ℂ) : ℂ :=
  ∏ i, z i ^ α i

/-- Multivariate Taylor term with its actual coefficient. -/
def tensorTerm (α : ι → ℕ) (z : ι → ℂ) : ℂ :=
  (productCoeff α : ℂ) * tensorMonomial α z

theorem tensorTerm_factor (α : ι → ℕ) (z : ι → ℂ) :
    tensorTerm α z = ∏ i, coeffTerm (z i) (α i) := by
  unfold tensorTerm productCoeff tensorMonomial coeffTerm
  rw [Complex.ofReal_prod, ← Finset.prod_mul_distrib]

/-- Finite product of one-dimensional Taylor truncations. -/
def tensorTruncation (M : ℕ) (z : ι → ℂ) : ℂ :=
  ∏ i, ∑ j ∈ Finset.range M, coeffTerm (z i) j

/-- Exact polynomial expansion of every tensor truncation. -/
theorem tensorTruncation_eq_sum (M : ℕ) (z : ι → ℂ) :
    tensorTruncation M z = ∑ α ∈ taylorBox ι M, tensorTerm α z := by
  unfold tensorTruncation taylorBox
  rw [Finset.prod_univ_sum]
  simp only [tensorTerm_factor]

/-- Pointwise convergence of the finite-box expansion to the actual
Blaschke product on the closed polydisc. -/
theorem tensorTruncation_tendsto (z : ι → ℂ) (hz : ∀ i, ‖z i‖ ≤ 1) :
    Tendsto (fun M : ℕ => tensorTruncation M z) atTop (𝓝 (productB z)) := by
  unfold tensorTruncation productB
  exact tendsto_finset_prod Finset.univ (fun i _ =>
    (coeff_series_hasSum (z i) (hz i)).tendsto_sum_nat)

/-- The geometric product coefficients give an exact finite-box mass. -/
theorem coeff_sq_partial_sum (M : ℕ) :
    (∑ j ∈ Finset.range M, (coeff j)^2) = 1-(1/2 : ℝ)^M := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, ih, coeff_sq]
    rw [pow_succ]
    ring

theorem tensor_mass_box (M : ℕ) :
    (∑ α ∈ taylorBox ι M, (productCoeff α)^2) =
      (1-(1/2 : ℝ)^M) ^ Fintype.card ι := by
  calc
    _ = ∑ α ∈ taylorBox ι M, ∏ i, (coeff (α i))^2 := by
      apply Finset.sum_congr rfl
      intro α _
      unfold productCoeff
      rw [← Finset.prod_pow]
    _ = ∏ _i : ι, ∑ j ∈ Finset.range M, (coeff j)^2 := by
      unfold taylorBox
      rw [Finset.prod_univ_sum]
    _ = _ := by simp [coeff_sq_partial_sum]

/-- Finite first moment of the one-dimensional geometric weights. -/
theorem coeff_first_moment (M : ℕ) :
    (∑ j ∈ Finset.range M, (j : ℝ) * (coeff j)^2) =
      1-((M : ℝ)+1)*(1/2 : ℝ)^M := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, ih, coeff_sq, Nat.cast_succ, pow_succ]
    ring

/-- Finite second moment (hence limiting mean one and variance two). -/
theorem coeff_second_moment (M : ℕ) :
    (∑ j ∈ Finset.range M, (j : ℝ)^2 * (coeff j)^2) =
      3-((M : ℝ)^2+2*(M : ℝ)+3)*(1/2 : ℝ)^M := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, ih, coeff_sq, Nat.cast_succ, pow_succ]
    ring

/-- The total degree of a nonnegative exponent vector. -/
def totalDegree (α : ι → ℕ) : ℕ := ∑ i, α i

theorem coordinate_le_totalDegree (α : ι → ℕ) (i : ι) :
    α i ≤ totalDegree α := by
  unfold totalDegree
  exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

/-- A Fejér band coefficient vanishes above the largest included degree. -/
theorem bandCoeff_zero_of_degree_gt (h d : ℕ) (α : ι → ℕ)
    (hα : d+h < totalDegree α) : bandCoeff h d α = 0 := by
  have hk : ((h : ℝ)+1) ≤ |((((totalDegree α : ℕ) : ℤ) - (d : ℤ)) : ℝ)| := by
    push_cast
    have ht : d+h+1 ≤ totalDegree α := by omega
    have htR : (d : ℝ)+(h : ℝ)+1 ≤ (totalDegree α : ℝ) := by exact_mod_cast ht
    exact le_trans (by linarith) (le_abs_self _)
  unfold bandCoeff
  change fejerWeight h (((totalDegree α : ℕ) : ℤ) - (d : ℤ))*productCoeff α = 0
  rw [fejerWeight_zero_of_abs_ge h _ (by simpa only [Int.cast_sub] using hk), zero_mul]

/-- The whole finite band is contained in the box with side d+h+1. -/
theorem bandCoeff_zero_outside_box (h d : ℕ) (α : ι → ℕ)
    (hα : α ∉ taylorBox ι (d+h+1)) : bandCoeff h d α = 0 := by
  apply bandCoeff_zero_of_degree_gt
  by_contra! hn
  apply hα
  rw [mem_taylorBox]
  intro i
  have hi := coordinate_le_totalDegree α i
  omega

/-- The finite band polynomial in the original variables. -/
def bandEval (h d : ℕ) (z : ι → ℂ) : ℂ :=
  ∑ α ∈ taylorBox ι (d+h+1), (bandCoeff h d α : ℂ)*tensorMonomial α z

/-- Its value is unchanged by any larger Cartesian Taylor truncation.
This is the exact finite-support reduction needed to pass to the limit. -/
theorem bandEval_eq_large_box (h d M : ℕ) (hM : d+h+1 ≤ M)
    (z : ι → ℂ) :
    bandEval h d z =
      ∑ α ∈ taylorBox ι M, (bandCoeff h d α : ℂ)*tensorMonomial α z := by
  unfold bandEval
  apply Finset.sum_subset (taylorBox_mono hM)
  intro α _ hα
  rw [bandCoeff_zero_outside_box h d α hα, Complex.ofReal_zero, zero_mul]

/-- Simultaneously rotate all variables by a unit phase. -/
theorem tensorMonomial_rotate (α : ι → ℕ) (z : ι → ℂ) (w : ℂ) :
    tensorMonomial α (fun i => w*z i) =
      w ^ totalDegree α * tensorMonomial α z := by
  unfold tensorMonomial totalDegree
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]

theorem tensorTerm_rotate (α : ι → ℕ) (z : ι → ℂ) (w : ℂ) :
    tensorTerm α (fun i => w*z i) = w ^ totalDegree α * tensorTerm α z := by
  unfold tensorTerm
  rw [tensorMonomial_rotate]
  ring

end BHProgressions.Blaschke

#print axioms BHProgressions.Blaschke.mem_taylorBox
#print axioms BHProgressions.Blaschke.taylorBox_mono
#print axioms BHProgressions.Blaschke.tensorTerm_factor
#print axioms BHProgressions.Blaschke.tensorTruncation_eq_sum
#print axioms BHProgressions.Blaschke.tensorTruncation_tendsto
#print axioms BHProgressions.Blaschke.coeff_sq_partial_sum
#print axioms BHProgressions.Blaschke.tensor_mass_box
#print axioms BHProgressions.Blaschke.coeff_first_moment
#print axioms BHProgressions.Blaschke.coeff_second_moment
#print axioms BHProgressions.Blaschke.coordinate_le_totalDegree
#print axioms BHProgressions.Blaschke.bandCoeff_zero_of_degree_gt
#print axioms BHProgressions.Blaschke.bandCoeff_zero_outside_box
#print axioms BHProgressions.Blaschke.bandEval_eq_large_box
#print axioms BHProgressions.Blaschke.tensorMonomial_rotate
#print axioms BHProgressions.Blaschke.tensorTerm_rotate

end
