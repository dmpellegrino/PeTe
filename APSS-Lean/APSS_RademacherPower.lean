module
public import APSS_RademacherExp
public import APSS_RademacherTypeSmall
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Data.Nat.Factorial.Basic

public section
open scoped BigOperators
namespace APSS

theorem abs_power_exp_domination (x p : ℝ) (hp : 0 ≤ p)
    (k : ℕ) (hk : p ≤ k) :
    |x|^p ≤ (k.factorial : ℝ)*(Real.exp x+Real.exp (-x)) := by
  have hfac : (0:ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have hfac1 : (1:ℝ) ≤ k.factorial := by exact_mod_cast Nat.factorial_pos k
  have h1 : |x|^p ≤ (k.factorial : ℝ)*Real.exp |x| := by
    by_cases hx : |x| ≤ 1
    · have hh := Real.rpow_le_one (abs_nonneg x) hx hp
      exact hh.trans (by
        have h := Real.one_le_exp (abs_nonneg x)
        nlinarith)
    · have hx1 : 1 ≤ |x| := le_of_lt (lt_of_not_ge hx)
      have hh := Real.rpow_le_rpow_of_exponent_le hx1 hk
      rw [Real.rpow_natCast] at hh
      exact hh.trans (by
        have h := (div_le_iff₀ hfac).mp
          (Real.pow_div_factorial_le_exp |x| (abs_nonneg x) k)
        linarith)
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ hfac.le)
  by_cases hx : 0 ≤ x
  · rw [abs_of_nonneg hx]
    linarith [Real.exp_pos (-x)]
  · rw [abs_of_nonpos (le_of_not_ge hx)]
    linarith [Real.exp_pos x]

/-- Scalar upper power estimate obtained from the certified MGF estimate.
The constant is not sharp but depends only on k ≥ p. -/
theorem rad_scalar_power_bound (n : ℕ) (b : Fin n → ℝ)
    (p : ℝ) (hp : 0 < p) (k : ℕ) (hk : p ≤ k) :
    radMean n (fun σ => |∑ i, radSign (σ i)*b i|^p) ≤
      (2*(k.factorial : ℝ)*Real.exp (1/2))*(∑ i, b i^2)^(p/2) := by
  let v : ℝ := ∑ i, b i^2
  have hv : 0 ≤ v := Finset.sum_nonneg fun _ _ => sq_nonneg _
  by_cases hz : v = 0
  · have hb (i : Fin n) : b i = 0 := by
      have h := Finset.single_le_sum (f := fun i => b i^2)
        (fun i _ => sq_nonneg (b i)) (Finset.mem_univ i)
      change b i^2 ≤ v at h
      rw [hz] at h
      nlinarith
    simp [hb, Real.zero_rpow hp.ne', Real.zero_rpow (by positivity : p/2 ≠ 0), radMean]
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
    have hpoint (σ : Fin n → Bool) :
        |∑ i, radSign (σ i)*c i|^p ≤ (k.factorial : ℝ)*
          (Real.exp (∑ i, radSign (σ i)*c i)+Real.exp (-(∑ i, radSign (σ i)*c i))) :=
      abs_power_exp_domination _ p hp.le k hk
    have hpos := rad_exp_bound n c
    rw [hc] at hpos
    have hneg := rad_exp_bound n (fun i => -c i)
    simp only [mul_neg, Finset.sum_neg_distrib, neg_sq, hc] at hneg
    have hbnd : radMean n (fun σ => |∑ i, radSign (σ i)*c i|^p) ≤
        2*(k.factorial : ℝ)*Real.exp (1/2) := by
      refine (radMean_mono hpoint).trans ?_
      rw [radMean_mul, radMean_add]
      have h := mul_le_mul_of_nonneg_left (add_le_add hpos hneg)
        (by positivity : 0 ≤ (k.factorial : ℝ))
      linarith
    have he (σ : Fin n → Bool) :
        |∑ i, radSign (σ i)*b i|^p = r^p*|∑ i, radSign (σ i)*c i|^p := by
      rw [hscale, abs_mul, abs_of_pos hr, Real.mul_rpow hr.le (abs_nonneg _)]
    simp_rw [he]
    rw [radMean_mul]
    have hmul := mul_le_mul_of_nonneg_left hbnd (Real.rpow_nonneg hr.le p)
    have hpr : r^p = v^(p/2) := by
      rw [show r = Real.sqrt v from rfl, Real.sqrt_eq_rpow, ← Real.rpow_mul hv]
      congr 1
      ring
    rw [hpr] at hmul ⊢
    exact hmul.trans_eq (mul_comm _ _)

#print axioms abs_power_exp_domination
#print axioms rad_scalar_power_bound
end APSS
