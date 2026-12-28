import BHProgressions.ZZFejerGrid

/-! The actual multivariate Fejér band contracts the polydisc supremum.
The proof uses finite Taylor truncations and finite root-of-unity
averages; the uniform geometric tail permits arbitrarily large grids. -/

noncomputable section

open scoped BigOperators Topology
open Filter

namespace BHProgressions.Blaschke

def partialTaylor (M : ℕ) (w : ℂ) : ℂ :=
  ∑ j ∈ Finset.range M, coeffTerm w j

/-- Exact geometric remainder after the first M+1 Taylor coefficients. -/
theorem partialTaylor_remainder (M : ℕ) (w : ℂ) (hw : ‖w‖ ≤ 1) :
    factor base w - partialTaylor (M+1) w =
      (-((base : ℂ)^2)*w)*(((base : ℂ)*w)^M)*(1-(base : ℂ)*w)⁻¹ := by
  induction M with
  | zero =>
    have hp : partialTaylor (0+1) w = (base : ℂ) := by
      simp [partialTaylor, coeffTerm, coeff]
    rw [hp, pow_zero, mul_one, ← factor_geometric_identity w hw]
    ring
  | succ M ih =>
    have hs : partialTaylor (M+1+1) w =
        partialTaylor (M+1) w + coeffTerm w (M+1) := by
      unfold partialTaylor
      exact Finset.sum_range_succ _ _
    rw [hs, sub_add_eq_sub_sub, ih, coeffTerm_succ, pow_succ]
    have hd := denominator_ne_zero base base_pos.le base_lt_one w hw
    field_simp [hd]; ring

/-- A geometric error bound independent of the choice of polydisc point. -/
theorem partialTaylor_error (M : ℕ) (w : ℂ) (hw : ‖w‖ ≤ 1) :
    ‖factor base w - partialTaylor (M+1) w‖ ≤ base^M*(1-base)⁻¹ := by
  let t : ℂ := (base : ℂ)*w
  have ht : ‖t‖ ≤ base := by
    unfold t
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos base_pos]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hw base_pos.le
  have hden : 1-base ≤ ‖1-t‖ := by
    have he := norm_add_le (1-t) t
    have he' : ‖(1 : ℂ)‖ ≤ ‖1-t‖+‖t‖ := by simpa using he
    rw [norm_one] at he'
    linarith
  have hb : 0 < 1-base := sub_pos.mpr base_lt_one
  have hi : ‖1-t‖⁻¹ ≤ (1-base)⁻¹ :=
    (inv_le_inv₀ (lt_of_lt_of_le hb hden) hb).mpr hden
  rw [partialTaylor_remainder M w hw]
  change ‖(-((base : ℂ)^2)*w)*t^M*(1-t)⁻¹‖ ≤ _
  rw [norm_mul, norm_mul, norm_mul, norm_neg, norm_pow, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos base_pos, norm_pow, norm_inv]
  have hn : base^2*‖w‖*‖t‖^M ≤ base^M := by
    have h1 : base^2*‖w‖ ≤ 1 := by
      rw [base_sq]
      have hp := mul_le_mul_of_nonneg_left hw (show 0 ≤ (1/2 : ℝ) by norm_num)
      linarith
    calc
      _ ≤ 1*‖t‖^M := mul_le_mul_of_nonneg_right h1 (pow_nonneg (norm_nonneg _) _)
      _ = ‖t‖^M := one_mul _
      _ ≤ base^M := pow_le_pow_left₀ (norm_nonneg _) ht _
  exact mul_le_mul hn hi (inv_nonneg.mpr (norm_nonneg _)) (pow_nonneg base_pos.le _)

theorem partialTaylor_norm_bound (M : ℕ) (w : ℂ) (hw : ‖w‖ ≤ 1) :
    ‖partialTaylor (M+1) w‖ ≤ 1+base^M*(1-base)⁻¹ := by
  calc
    _ = ‖factor base w-(factor base w-partialTaylor (M+1) w)‖ := by
      rw [sub_sub_cancel]
    _ ≤ ‖factor base w‖ + ‖factor base w-partialTaylor (M+1) w‖ :=
      norm_sub_le _ _
    _ ≤ _ := add_le_add (factor_norm_le_one base base_pos.le base_lt_one w hw)
      (partialTaylor_error M w hw)

theorem tensorTruncation_norm_bound {ι : Type*} [Fintype ι]
    (M : ℕ) (z : ι → ℂ) (hz : ∀ i, ‖z i‖ ≤ 1) :
    ‖tensorTruncation (M+1) z‖ ≤ (1+base^M*(1-base)⁻¹)^Fintype.card ι := by
  unfold tensorTruncation
  rw [norm_prod]
  calc
    _ ≤ ∏ _i : ι, (1+base^M*(1-base)⁻¹) := by
      apply Finset.prod_le_prod
      · intro i _
        exact norm_nonneg _
      · intro i _
        exact partialTaylor_norm_bound M (z i) (hz i)
    _ = _ := by simp

theorem phaseMode_add {N : ℕ} [NeZero N] (j k : ℤ) (x : PhaseGrid N) :
    phaseMode (j+k) x = phaseMode j x * phaseMode k x :=
  Grid.frequency_add _ _ _

theorem phaseMode_nat_pow {N : ℕ} [NeZero N] (j : ℕ) (x : PhaseGrid N) :
    phaseMode (j : ℤ) x = phaseMode 1 x ^ j := by
  induction j with
  | zero => simpa using phaseMode_zero x
  | succ j ih =>
    rw [Nat.cast_succ, phaseMode_add, ih, pow_succ]

theorem totalDegree_le_box {ι : Type*} [Fintype ι] (α : ι → ℕ) (M : ℕ)
    (ha : α ∈ taylorBox ι M) :
    totalDegree α ≤ Fintype.card ι*M := by
  unfold totalDegree
  calc
    _ ≤ ∑ _i : ι, M := by
      apply Finset.sum_le_sum
      intro i _
      exact (mem_taylorBox.mp ha i).le
    _ = _ := by simp

/-- Exact discrete convolution identity for every finite Taylor expansion.
The grid size excludes aliasing for all degrees in this expansion. -/
theorem gridFejer_truncation {ι : Type*} [Fintype ι]
    {N : ℕ} [NeZero N] (h d M : ℕ)
    (hN : h+Fintype.card ι*M+d < N) (z : ι → ℂ) :
    gridFejerAvg h (fun x : PhaseGrid N =>
      phaseMode (-(d : ℤ)) x *
        tensorTruncation M (fun i => phaseMode 1 x * z i)) =
      ∑ α ∈ taylorBox ι M, (bandCoeff h d α : ℂ)*tensorMonomial α z := by
  classical
  have hrot (x : PhaseGrid N) :
      phaseMode (-(d : ℤ)) x *
        tensorTruncation M (fun i => phaseMode 1 x * z i) =
      ∑ α ∈ taylorBox ι M,
        tensorTerm α z * phaseMode (((totalDegree α : ℕ) : ℤ)-(d : ℤ)) x := by
    rw [tensorTruncation_eq_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro α _
    rw [tensorTerm_rotate, ← phaseMode_nat_pow]
    have he : (-(d : ℤ)) + ((totalDegree α : ℕ) : ℤ) =
        ((totalDegree α : ℕ) : ℤ)-(d : ℤ) := by ring
    rw [← he, phaseMode_add]
    ring
  unfold gridFejerAvg
  calc
    _ = Fourier.avg Finset.univ (gridFejerWeight h)
        (fun x : PhaseGrid N => ∑ α ∈ taylorBox ι M,
          tensorTerm α z * phaseMode (((totalDegree α : ℕ) : ℤ)-(d : ℤ)) x) := by
      apply Fourier.avg_congr
      intro x _
      exact hrot x
    _ = _ := by
      rw [Fourier.avg_sum]
      apply Finset.sum_congr rfl
      intro α ha
      rw [Fourier.avg_mul_left]
      have hb : ∀ j ∈ Finset.range (h+1), ∀ l ∈ Finset.range (h+1),
          -(N : ℤ) < (j : ℤ)-(l : ℤ)+(((totalDegree α : ℕ) : ℤ)-(d : ℤ)) ∧
          (j : ℤ)-(l : ℤ)+(((totalDegree α : ℕ) : ℤ)-(d : ℤ)) < (N : ℤ) := by
        intro j hj l hl
        have hj' := Finset.mem_range.mp hj
        have hl' := Finset.mem_range.mp hl
        have hd := totalDegree_le_box α M ha
        omega
      change tensorTerm α z *
          gridFejerAvg h (phaseMode (N := N) (((totalDegree α : ℕ) : ℤ)-(d : ℤ))) = _
      rw [gridFejer_fourier h _ hb]
      unfold tensorTerm bandCoeff totalDegree
      rw [Complex.ofReal_mul]
      ring

/-- Uniform estimates for the band polynomial at an arbitrary large finite
truncation, with the concrete no-aliasing grid chosen automatically. -/
theorem bandEval_truncation_bound {ι : Type*} [Fintype ι]
    (h d M : ℕ) (hM : d+h ≤ M) (z : ι → ℂ) (hz : ∀ i, ‖z i‖ ≤ 1) :
    ‖bandEval h d z‖ ≤ (1+base^M*(1-base)⁻¹)^Fintype.card ι := by
  let N := h+Fintype.card ι*(M+1)+d+1
  have hN : h+Fintype.card ι*(M+1)+d < N := by dsimp [N]; omega
  have hN' : 0 < N := by omega
  letI : NeZero N := ⟨hN'.ne'⟩
  have hlarge : d+h+1 ≤ M+1 := by omega
  rw [bandEval_eq_large_box h d (M+1) hlarge, ← gridFejer_truncation h d (M+1) hN z]
  apply gridFejer_norm_le h (show h<N by omega)
  intro x
  rw [norm_mul, phaseMode_norm, one_mul]
  apply tensorTruncation_norm_bound
  intro i
  rw [norm_mul, phaseMode_norm, one_mul]
  exact hz i

/-- Taking the uniform geometric error to zero proves the exact
contractivity of the finite Blaschke–Fejér band on the closed polydisc. -/
theorem bandEval_norm_le_one {ι : Type*} [Fintype ι]
    (h d : ℕ) (z : ι → ℂ) (hz : ∀ i, ‖z i‖ ≤ 1) :
    ‖bandEval h d z‖ ≤ 1 := by
  have hp : Tendsto (fun M : ℕ => base^M) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one base_pos.le base_lt_one
  have hp' : Tendsto (fun M : ℕ => 1+base^M*(1-base)⁻¹) atTop (𝓝 (1 : ℝ)) := by
    simpa only [zero_mul, add_zero] using
      (tendsto_const_nhds.add (hp.mul_const (1-base)⁻¹) :
        Tendsto (fun M : ℕ => (1 : ℝ)+base^M*(1-base)⁻¹) atTop (𝓝 (1+0*(1-base)⁻¹)))
  have hp'' : Tendsto (fun M : ℕ => (1+base^M*(1-base)⁻¹)^Fintype.card ι)
      atTop (𝓝 (1 : ℝ)) := by
    simpa only [one_pow] using hp'.pow (Fintype.card ι)
  apply ge_of_tendsto hp''
  filter_upwards [eventually_ge_atTop (d+h)] with M hM
  exact bandEval_truncation_bound h d M hM z hz

end BHProgressions.Blaschke

#print axioms BHProgressions.Blaschke.partialTaylor_remainder
#print axioms BHProgressions.Blaschke.partialTaylor_error
#print axioms BHProgressions.Blaschke.partialTaylor_norm_bound
#print axioms BHProgressions.Blaschke.tensorTruncation_norm_bound
#print axioms BHProgressions.Blaschke.phaseMode_add
#print axioms BHProgressions.Blaschke.phaseMode_nat_pow
#print axioms BHProgressions.Blaschke.totalDegree_le_box
#print axioms BHProgressions.Blaschke.gridFejer_truncation
#print axioms BHProgressions.Blaschke.bandEval_truncation_bound
#print axioms BHProgressions.Blaschke.bandEval_norm_le_one

end
