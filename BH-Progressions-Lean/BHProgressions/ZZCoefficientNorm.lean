import BHProgressions.Deletion
import BHProgressions.ReflectionPower
import BHProgressions.ZTorusNorm

/-! Squared coefficient norm and normalization for Theorems A and B.
Use s=m/(m+1), q=2s and the same squared masses as the concentration
and reflection modules. The dimension bound follows from finite Hölder. -/
open scoped BigOperators
namespace BHProgressions.CoefficientNorm

variable {I Ω : Type*}

noncomputable def s (m : ℕ) : ℝ := (m : ℝ) / ((m : ℝ) + 1)
noncomputable def q (m : ℕ) : ℝ := 2 * s m

noncomputable def powerMass (r : ℝ) (S : Finset I) (a : I → ℂ) : ℝ :=
  ∑ i ∈ S, (‖a i‖ ^ 2) ^ r

noncomputable def coefficientSq (m : ℕ) (S : Finset I) (a : I → ℂ) : ℝ :=
  (powerMass (s m) S a) ^ (1 / s m)

theorem s_pos (m : ℕ) (hm : 0 < m) : 0 < s m := by
  unfold s
  have hmr : 0 < (m : ℝ) := by exact_mod_cast hm
  exact div_pos hmr (by positivity)

theorem s_le_one (m : ℕ) : s m ≤ 1 := by
  unfold s
  apply (div_le_iff₀ (show 0 < (m : ℝ) + 1 by positivity)).2
  linarith

theorem s_cancel (m : ℕ) (hm : 0 < m) : s m * (1 / s m) = 1 := by
  field_simp [ne_of_gt (s_pos m hm)]

theorem card_exponent (m : ℕ) (hm : 0 < m) :
    (1 - s m) * (1 / s m) = 1 / (m : ℝ) := by
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
  have h1 : (m : ℝ) + 1 ≠ 0 := by positivity
  unfold s
  field_simp [hmR, h1, div_ne_zero hmR h1]

theorem powerMass_nonneg (r : ℝ) (S : Finset I) (a : I → ℂ) :
    0 ≤ powerMass r S a := by
  unfold powerMass
  exact Finset.sum_nonneg (fun i hi => Real.rpow_nonneg (sq_nonneg ‖a i‖) r)

/-- The above definition is precisely the square of the usual ℓ_q
coefficient norm when q=2m/(m+1). -/
theorem coefficientSq_eq_q (m : ℕ) (hm : 0 < m) (S : Finset I) (a : I → ℂ) :
    coefficientSq m S a = (∑ i ∈ S, ‖a i‖ ^ q m) ^ (2 / q m) := by
  have hsum : powerMass (s m) S a = ∑ i ∈ S, ‖a i‖ ^ q m := by
    unfold powerMass
    apply Finset.sum_congr rfl
    intro i hi
    rw [← Real.rpow_natCast ‖a i‖ 2, ← Real.rpow_mul (norm_nonneg (a i))]
    simp [q]
  have hp : 1 / s m = 2 / q m := by
    unfold q
    field_simp [ne_of_gt (s_pos m hm)]
  unfold coefficientSq
  rw [hsum, hp]

/-- General finite-support coefficient comparison:
‖a‖_q² ≤ N^(1/m) times the coefficient energy. -/
theorem coefficientSq_le_card_energy (m : ℕ) (hm : 0 < m)
    (S : Finset I) (a : I → ℂ) :
    coefficientSq m S a ≤ (S.card : ℝ) ^ (1 / (m : ℝ)) * Deletion.energy S a := by
  have hs0 := s_pos m hm
  have hs1 := s_le_one m
  have hE := Deletion.energy_nonneg S a
  have hcard : 0 ≤ (S.card : ℝ) := by positivity
  have H := ReflectionPower.holder_sum_power S (fun i => ‖a i‖ ^ 2)
      (s m) hs0 hs1 (fun i => sq_nonneg ‖a i‖)
  change powerMass (s m) S a ≤
    (S.card : ℝ) ^ (1 - s m) * (Deletion.energy S a) ^ s m at H
  unfold coefficientSq
  calc
    _ ≤ ((S.card : ℝ) ^ (1 - s m) * (Deletion.energy S a) ^ s m) ^ (1 / s m) :=
      Real.rpow_le_rpow (powerMass_nonneg _ S a) H (by positivity)
    _ = (S.card : ℝ) ^ (1 / (m : ℝ)) * Deletion.energy S a := by
      rw [Real.mul_rpow (Real.rpow_nonneg hcard _) (Real.rpow_nonneg hE _),
        ← Real.rpow_mul hcard, ← Real.rpow_mul hE,
        card_exponent m hm, s_cancel m hm, Real.rpow_one]

/-- Normalized form used in the near-extremizer concentration step. -/
theorem coefficientSq_unit_energy (m : ℕ) (hm : 0 < m)
    (S : Finset I) (a : I → ℂ) (hE : Deletion.energy S a = 1) :
    coefficientSq m S a ≤ (S.card : ℝ) ^ (1 / (m : ℝ)) := by
  simpa only [hE, mul_one] using coefficientSq_le_card_energy m hm S a

theorem energy_scale (S : Finset I) (a : I → ℂ) (t : ℂ) :
    Deletion.energy S (fun i => t * a i) =
      ‖t‖ ^ 2 * Deletion.energy S a := by
  unfold Deletion.energy
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [norm_mul, mul_pow]

theorem powerMass_scale (r : ℝ) (S : Finset I) (a : I → ℂ) (t : ℂ) :
    powerMass r S (fun i => t * a i) = (‖t‖ ^ 2) ^ r * powerMass r S a := by
  unfold powerMass
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [norm_mul, mul_pow, Real.mul_rpow (sq_nonneg ‖t‖) (sq_nonneg ‖a i‖)]

/-- Homogeneity of the squared coefficient norm. -/
theorem coefficientSq_scale (m : ℕ) (hm : 0 < m) (S : Finset I) (a : I → ℂ) (t : ℂ) :
    coefficientSq m S (fun i => t * a i) = ‖t‖ ^ 2 * coefficientSq m S a := by
  unfold coefficientSq
  rw [powerMass_scale, Real.mul_rpow (Real.rpow_nonneg (sq_nonneg ‖t‖) _)
      (powerMass_nonneg _ S a), ← Real.rpow_mul (sq_nonneg ‖t‖),
      s_cancel m hm, Real.rpow_one]

theorem energy_pos_of_nonzero (S : Finset I) (a : I → ℂ)
    (ha : ∃ i ∈ S, a i ≠ 0) : 0 < Deletion.energy S a := by
  obtain ⟨i, hi, hne⟩ := ha
  unfold Deletion.energy
  have hp : 0 < ‖a i‖ ^ 2 := pow_pos (norm_pos_iff.mpr hne) 2
  have hle : ‖a i‖ ^ 2 ≤ ∑ j ∈ S, ‖a j‖ ^ 2 :=
    Finset.single_le_sum (fun j hj => sq_nonneg ‖a j‖) hi
  exact hp.trans_le hle

noncomputable def normalizationScalar (S : Finset I) (a : I → ℂ) : ℂ :=
  ((Real.sqrt (Deletion.energy S a))⁻¹ : ℝ)

noncomputable def normalized (S : Finset I) (a : I → ℂ) : I → ℂ :=
  fun i => normalizationScalar S a * a i

theorem normalizationScalar_nonzero (S : Finset I) (a : I → ℂ)
    (hE : 0 < Deletion.energy S a) : normalizationScalar S a ≠ 0 := by
  have hsqrt : Real.sqrt (Deletion.energy S a) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.2 hE)
  unfold normalizationScalar
  exact_mod_cast (inv_ne_zero hsqrt)

theorem normalizationScalar_norm_sq (S : Finset I) (a : I → ℂ)
    (hE : 0 < Deletion.energy S a) :
    ‖normalizationScalar S a‖ ^ 2 = (Deletion.energy S a)⁻¹ := by
  unfold normalizationScalar
  rw [Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), inv_pow, Real.sq_sqrt hE.le]

theorem normalized_nonzero_iff (S : Finset I) (a : I → ℂ)
    (hE : 0 < Deletion.energy S a) (i : I) :
    normalized S a i ≠ 0 ↔ a i ≠ 0 := by
  constructor
  · intro h hc
    exact h (by simp [normalized, hc])
  · intro hc
    exact mul_ne_zero (normalizationScalar_nonzero S a hE) hc

theorem normalized_energy (S : Finset I) (a : I → ℂ)
    (hE : 0 < Deletion.energy S a) :
    Deletion.energy S (normalized S a) = 1 := by
  unfold normalized
  rw [energy_scale, normalizationScalar_norm_sq S a hE, inv_mul_cancel₀ (ne_of_gt hE)]

theorem normalized_coefficientSq (m : ℕ) (hm : 0 < m) (S : Finset I)
    (a : I → ℂ) (hE : 0 < Deletion.energy S a) :
    coefficientSq m S (normalized S a) = coefficientSq m S a / Deletion.energy S a := by
  unfold normalized
  rw [coefficientSq_scale m hm, normalizationScalar_norm_sq S a hE, div_eq_mul_inv]
  ring

/-- Normalization divides the squared supremum by the very same positive
energy, so all squared norm comparisons are preserved. -/
theorem normalized_supNorm_sq [Nonempty Ω] (S : Finset I) (a : I → ℂ)
    (χ : I → Ω → ℂ) (hu : ∀ i z, ‖χ i z‖ = 1)
    (hE : 0 < Deletion.energy S a) :
    (TorusNorm.supNorm S (normalized S a) χ) ^ 2 =
      (TorusNorm.supNorm S a χ) ^ 2 / Deletion.energy S a := by
  classical
  unfold normalized
  rw [TorusNorm.supNorm_scale S a χ hu, mul_pow, normalizationScalar_norm_sq S a hE,
    div_eq_mul_inv]
  ring

/-- A strict violation persists exactly after unit-energy normalization. -/
theorem normalized_violation_iff [Nonempty Ω] (m : ℕ) (hm : 0 < m)
    (S : Finset I) (a : I → ℂ) (χ : I → Ω → ℂ)
    (hu : ∀ i z, ‖χ i z‖ = 1) (hE : 0 < Deletion.energy S a) :
    ((TorusNorm.supNorm S (normalized S a) χ) ^ 2 <
      coefficientSq m S (normalized S a)) ↔
      ((TorusNorm.supNorm S a χ) ^ 2 < coefficientSq m S a) := by
  rw [normalized_supNorm_sq S a χ hu hE, normalized_coefficientSq m hm S a hE,
    div_lt_div_iff_of_pos_right hE]

/-- The same normalization equivalence for non-strict inequalities. -/
theorem normalized_comparison_iff [Nonempty Ω] (m : ℕ) (hm : 0 < m)
    (S : Finset I) (a : I → ℂ) (χ : I → Ω → ℂ)
    (hu : ∀ i z, ‖χ i z‖ = 1) (hE : 0 < Deletion.energy S a) :
    ((TorusNorm.supNorm S (normalized S a) χ) ^ 2 ≤
      coefficientSq m S (normalized S a)) ↔
      ((TorusNorm.supNorm S a χ) ^ 2 ≤ coefficientSq m S a) := by
  rw [normalized_supNorm_sq S a χ hu hE, normalized_coefficientSq m hm S a hE,
    div_le_div_iff_of_pos_right hE]

end BHProgressions.CoefficientNorm

#print axioms BHProgressions.CoefficientNorm.s_pos
#print axioms BHProgressions.CoefficientNorm.s_le_one
#print axioms BHProgressions.CoefficientNorm.s_cancel
#print axioms BHProgressions.CoefficientNorm.card_exponent
#print axioms BHProgressions.CoefficientNorm.powerMass_nonneg
#print axioms BHProgressions.CoefficientNorm.coefficientSq_eq_q
#print axioms BHProgressions.CoefficientNorm.coefficientSq_le_card_energy
#print axioms BHProgressions.CoefficientNorm.coefficientSq_unit_energy
#print axioms BHProgressions.CoefficientNorm.energy_scale
#print axioms BHProgressions.CoefficientNorm.powerMass_scale
#print axioms BHProgressions.CoefficientNorm.coefficientSq_scale
#print axioms BHProgressions.CoefficientNorm.energy_pos_of_nonzero
#print axioms BHProgressions.CoefficientNorm.normalizationScalar_nonzero
#print axioms BHProgressions.CoefficientNorm.normalizationScalar_norm_sq
#print axioms BHProgressions.CoefficientNorm.normalized_nonzero_iff
#print axioms BHProgressions.CoefficientNorm.normalized_energy
#print axioms BHProgressions.CoefficientNorm.normalized_coefficientSq
#print axioms BHProgressions.CoefficientNorm.normalized_supNorm_sq
#print axioms BHProgressions.CoefficientNorm.normalized_violation_iff
#print axioms BHProgressions.CoefficientNorm.normalized_comparison_iff
