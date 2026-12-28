module
public import APSS_RademacherPower
public import Mathlib.Analysis.MeanInequalities

public section
open scoped BigOperators
namespace APSS

/-- Finite Minkowski inequality for sums of nonnegative vectors, obtained
by iteration of Mathlib's Minkowski inequality. -/
theorem finite_minkowski_nonneg {ι κ : Type*} [Fintype ι]
    (s : Finset κ) (x : κ → ι → ℝ) (hx : ∀ k i, 0 ≤ x k i)
    (r : ℝ) (hr : 1 ≤ r) :
    (∑ i, (∑ k ∈ s, x k i)^r)^(1/r) ≤
      ∑ k ∈ s, (∑ i, (x k i)^r)^(1/r) := by
  classical
  have hr0 : 0 < r := by linarith
  induction s using Finset.induction_on with
  | empty => simp [Real.zero_rpow hr0.ne', Real.zero_rpow (inv_ne_zero hr0.ne')]
  | insert k s hks ih =>
    simp only [Finset.sum_insert hks]
    exact (Real.Lp_add_le_of_nonneg Finset.univ (f := fun i => x k i)
      (g := fun i => ∑ j ∈ s, x j i) hr (fun i _ => hx k i)
      (fun i _ => Finset.sum_nonneg fun j _ => hx j i)).trans
      (add_le_add le_rfl ih)

/-- Rademacher p-power estimate on the unit ball of finite-dimensional ell_p,
p ≥ 2. Only scalar moment and Minkowski are used, so the constant does not
depend on either dimension or the number of vectors. -/
theorem rad_lp_power_large {n N : ℕ} (x : Fin N → Fin n → ℝ)
    (p : ℝ) (hp : 2 ≤ p) (k : ℕ) (hk : p ≤ k)
    (hx : ∀ j, (∑ i, |x j i|^p) ≤ 1) :
    radMean N (fun σ => ∑ i, |∑ j, radSign (σ j)*x j i|^p) ≤
      (2*(k.factorial : ℝ)*Real.exp (1/2))*(N : ℝ)^(p/2) := by
  have hp0 : 0 < p := by linarith
  let C : ℝ := 2*(k.factorial : ℝ)*Real.exp (1/2)
  let r := p/2
  have hr : 1 ≤ r := by dsimp [r]; linarith
  have hr0 : 0 < r := by linarith
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have he (j : Fin N) (i : Fin n) : ((x j i)^2)^r = |x j i|^p := by
    rw [← sq_abs, ← Real.rpow_two, ← Real.rpow_mul (abs_nonneg _)]
    congr 1
    dsimp [r]
    ring
  have hM := finite_minkowski_nonneg (Finset.univ : Finset (Fin N))
    (fun j i => (x j i)^2) (fun _ _ => sq_nonneg _) r hr
  simp_rw [he] at hM
  have hsum : (∑ i : Fin n, (∑ j : Fin N, (x j i)^2)^r)^(1/r) ≤ (N : ℝ) := by
    refine hM.trans ?_
    calc
      _ ≤ ∑ _ : Fin N, (1:ℝ) := Finset.sum_le_sum fun j _ => by
        simpa only [Real.one_rpow] using
          Real.rpow_le_rpow (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (abs_nonneg _) _)
            (hx j) (by positivity : 0 ≤ 1/r)
      _ = _ := by simp
  have hsum0 : 0 ≤ ∑ i : Fin n, (∑ j : Fin N, (x j i)^2)^r :=
    Finset.sum_nonneg fun i _ => Real.rpow_nonneg (Finset.sum_nonneg fun j _ => sq_nonneg _) _
  have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg hsum0 _) hsum hr0.le
  rw [← Real.rpow_mul hsum0, one_div_mul_cancel hr0.ne', Real.rpow_one] at hrpow
  rw [radMean_sum]
  calc
    _ ≤ ∑ i, C*(∑ j, (x j i)^2)^r := Finset.sum_le_sum fun i _ =>
      rad_scalar_power_bound N (fun j => x j i) p hp0 k hk
    _ = C*(∑ i, (∑ j, (x j i)^2)^r) := by rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left hrpow hC

#print axioms finite_minkowski_nonneg
#print axioms rad_lp_power_large
end APSS
