module
public import APSS_RademacherPower

public section
open scoped BigOperators
namespace APSS

/-- A universal constant, sufficient for the lower Khintchine estimate. -/
@[expose] noncomputable def khLower : ℝ :=
  1 / (2 * (2 * ((4:ℕ).factorial : ℝ) * Real.exp (1/2) + 1))

theorem khLower_pos : 0 < khLower := by
  unfold khLower
  positivity

/-- For a normalized Rademacher sum, its first absolute moment is bounded
below using just its second and fourth moments. -/
theorem rad_first_lower_unit (n : ℕ) (b : Fin n → ℝ)
    (hvar : (∑ i, b i^2) = 1) :
    khLower ≤ radMean n (fun σ => |∑ i, radSign (σ i)*b i|) := by
  let K : ℝ := 2 * ((4:ℕ).factorial : ℝ) * Real.exp (1/2)
  let a := K+1
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have ha : 0 < a := by dsimp [a]; linarith
  have ha2 : 0 < a^2 := sq_pos_of_pos ha
  have hKa : 2*K ≤ a^2 := by dsimp [a]; nlinarith [sq_nonneg K]
  let S (σ : Fin n → Bool) := ∑ i, radSign (σ i)*b i
  have hp (σ : Fin n → Bool) :
      (S σ)^2 ≤ a * |S σ| + (a^2)⁻¹ * |S σ|^4 := by
    rw [← sq_abs]
    have hS : 0 ≤ |S σ| := abs_nonneg _
    by_cases h : |S σ| ≤ a
    · have h1 := mul_le_mul_of_nonneg_right h hS
      have h2 : 0 ≤ (a^2)⁻¹ * |S σ|^4 := by positivity
      nlinarith
    · have h1 : a^2 ≤ |S σ|^2 := by
        nlinarith [mul_nonneg (sub_nonneg.mpr (le_of_not_ge h)) (show 0 ≤ a + |S σ| by positivity)]
      have h2 : |S σ|^2 ≤ |S σ|^4 / a^2 := by
        apply (le_div_iff₀ ha2).2
        nlinarith [mul_le_mul_of_nonneg_right h1 (sq_nonneg |S σ|)]
      rw [div_eq_inv_mul] at h2
      exact h2.trans (le_add_of_nonneg_left (mul_nonneg ha.le hS))
  have h4 := rad_scalar_power_bound n b 4 (by norm_num) 4 (by norm_num)
  have h4' : radMean n (fun σ => |S σ|^4) ≤ K := by
    norm_num [S, K, hvar] at h4 ⊢
    exact h4
  have h := radMean_mono hp
  rw [radMean_add, radMean_mul, radMean_mul] at h
  have h2 : radMean n (fun σ => (S σ)^2) = 1 :=
    (rad_second_moment n b).trans hvar
  rw [h2] at h
  have hbound : (a^2)⁻¹ * K ≤ 1/2 := by
    rw [← div_eq_inv_mul]
    apply (div_le_iff₀ ha2).2
    linarith
  have hmean : 1/2 ≤ a*radMean n (fun σ => |S σ|) := by
    have hh := mul_le_mul_of_nonneg_left h4' (inv_nonneg.mpr ha2.le)
    linarith
  change 1/(2*a) ≤ _
  apply (div_le_iff₀ (by positivity : 0 < 2*a)).2
  linarith

/-- The lower Khintchine estimate at every finite q >= 1, in power form.
No probabilistic axioms beyond the finite sign average are needed. -/
theorem rad_lower_moment (n : ℕ) (b : Fin n → ℝ) (q : ℝ) (hq : 1 ≤ q) :
    khLower^q * (∑ i, b i^2)^(q/2) ≤
      radMean n (fun σ => |∑ i, radSign (σ i)*b i|^q) := by
  have hq0 : 0 < q := by linarith
  let v : ℝ := ∑ i, b i^2
  have hv : 0 ≤ v := Finset.sum_nonneg fun _ _ => sq_nonneg _
  by_cases hz : v = 0
  · change khLower^q * v^(q/2) ≤ _
    rw [hz, Real.zero_rpow (by positivity : q/2 ≠ 0), mul_zero]
    exact radMean_nonneg _ (fun σ => Real.rpow_nonneg (abs_nonneg _) _)
  · let r := Real.sqrt v
    have hr : 0 < r := Real.sqrt_pos_of_pos (lt_of_le_of_ne hv (Ne.symm hz))
    have hr2 : r^2 = v := Real.sq_sqrt hv
    let c : Fin n → ℝ := fun i => b i/r
    have hc : ∑ i, (c i)^2 = 1 := by
      simp only [c, div_pow, ← Finset.sum_div]
      change v/r^2 = 1
      rw [hr2, div_self hz]
    have hscale (σ : Fin n → Bool) :
        (∑ i, radSign (σ i)*b i) = r*(∑ i, radSign (σ i)*c i) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      dsimp [c]
      field_simp
    have h₁ := rad_first_lower_unit n c hc
    have h₂ := radMean_jensen (fun σ => |∑ i, radSign (σ i)*c i|)
      (fun _ => abs_nonneg _) hq
    have h₃ := (Real.rpow_le_rpow khLower_pos.le h₁ hq0.le).trans h₂
    have he (σ : Fin n → Bool) :
        |∑ i, radSign (σ i)*b i|^q = r^q*|∑ i, radSign (σ i)*c i|^q := by
      rw [hscale, abs_mul, abs_of_pos hr, Real.mul_rpow hr.le (abs_nonneg _)]
    simp_rw [he]
    rw [radMean_mul]
    have hpr : r^q = v^(q/2) := by
      rw [show r = Real.sqrt v from rfl, Real.sqrt_eq_rpow, ← Real.rpow_mul hv]
      congr 1
      ring
    rw [← hpr]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left h₃ (Real.rpow_nonneg hr.le _)

#print axioms khLower_pos
#print axioms rad_first_lower_unit
#print axioms rad_lower_moment
end APSS
