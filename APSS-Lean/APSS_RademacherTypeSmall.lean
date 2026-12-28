module
public import APSS_RademacherBounds
public import Mathlib.Algebra.BigOperators.Field

public section
open scoped BigOperators
namespace APSS

theorem radMean_nonneg {n : ℕ} (f : (Fin n → Bool) → ℝ)
    (hf : ∀ σ, 0 ≤ f σ) : 0 ≤ radMean n f :=
  div_nonneg (Finset.sum_nonneg fun σ _ => hf σ) (by positivity)

theorem radMean_sum {n : ℕ} {ι : Type*} [Fintype ι]
    (f : (Fin n → Bool) → ι → ℝ) :
    radMean n (fun σ => ∑ i, f σ i) = ∑ i, radMean n (fun σ => f σ i) := by
  unfold radMean
  rw [Finset.sum_comm, Finset.sum_div]

theorem radMean_jensen {n : ℕ} (f : (Fin n → Bool) → ℝ)
    (hf : ∀ σ, 0 ≤ f σ) {p : ℝ} (hp : 1 ≤ p) :
    (radMean n f)^p ≤ radMean n (fun σ => (f σ)^p) := by
  have h := Real.rpow_arith_mean_le_arith_mean_rpow Finset.univ
    (fun _ : Fin n → Bool => ((2:ℝ)^n)⁻¹) f
    (fun _ _ => by positivity)
    (by simp)
    (fun i _ => hf i) hp
  simpa only [radMean, ← div_eq_inv_mul, ← Finset.sum_div] using h

theorem radMean_moment_le {n : ℕ} (f : (Fin n → Bool) → ℝ)
    (hf : ∀ σ, 0 ≤ f σ) {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) :
    radMean n (fun σ => (f σ)^p) ≤
      (radMean n (fun σ => (f σ)^q))^(p/q) := by
  have hq : 0 < q := lt_of_lt_of_le hp hpq
  have hr : 1 ≤ q/p := (le_div_iff₀ hp).2 (by simpa using hpq)
  have h := radMean_jensen (fun σ => (f σ)^p)
    (fun σ => Real.rpow_nonneg (hf σ) _) hr
  have he (σ : Fin n → Bool) : ((f σ)^p)^(q/p) = (f σ)^q := by
    rw [← Real.rpow_mul (hf σ)]
    congr 1
    field_simp
  simp_rw [he] at h
  have hn : 0 ≤ radMean n (fun σ => (f σ)^p) :=
    radMean_nonneg _ (fun σ => Real.rpow_nonneg (hf σ) _)
  have hh := Real.rpow_le_rpow (Real.rpow_nonneg hn _) h
    (by positivity : 0 ≤ p/q)
  rw [← Real.rpow_mul hn] at hh
  have he' : (q/p)*(p/q) = 1 := by field_simp
  rwa [he', Real.rpow_one] at hh

theorem sum_rpow_subadditive {ι : Type*} (s : Finset ι)
    (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i) {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) :
    (∑ i ∈ s, f i)^p ≤ ∑ i ∈ s, (f i)^p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Real.zero_rpow hp.ne']
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (Real.rpow_add_le_add_rpow (hf i)
      (Finset.sum_nonneg fun j _ => hf j) hp.le hp1).trans (add_le_add le_rfl ih)

/-- Scalar upper moment for 0 < p ≤ 2: constant one, without Khinchine. -/
theorem rad_scalar_small_moment (n : ℕ) (b : Fin n → ℝ)
    {p : ℝ} (hp : 0 < p) (hp2 : p ≤ 2) :
    radMean n (fun σ => |∑ i, radSign (σ i)*b i|^p) ≤ ∑ i, |b i|^p := by
  have hh := radMean_moment_le (fun σ => |∑ i, radSign (σ i)*b i|)
    (fun _ => abs_nonneg _) hp hp2
  simp only [Real.rpow_two, sq_abs, rad_second_moment] at hh
  refine hh.trans ?_
  have h := sum_rpow_subadditive Finset.univ (fun i => (b i)^2)
    (fun _ => sq_nonneg _) (by positivity : 0 < p/2) (by linarith : p/2 ≤ 1)
  have he (i : Fin n) : (b i ^ 2)^(p/2) = |b i|^p := by
    rw [← sq_abs, ← Real.rpow_two, ← Real.rpow_mul (abs_nonneg _)]
    congr 1
    ring
  simpa only [he] using h

/-- Type p in finite-dimensional real ell_p for 1 ≤ p ≤ 2, expressed as the
power sum rather than a separately bundled norm. -/
theorem rad_lp_type_small {n N : ℕ} (x : Fin N → Fin n → ℝ)
    {p : ℝ} (hp : 0 < p) (hp2 : p ≤ 2) :
    radMean N (fun σ => ∑ i, |∑ k, radSign (σ k)*x k i|^p) ≤
      ∑ k, ∑ i, |x k i|^p := by
  rw [radMean_sum, Finset.sum_comm]
  exact Finset.sum_le_sum fun i _ => rad_scalar_small_moment N (fun k => x k i) hp hp2

#print axioms radMean_nonneg
#print axioms radMean_sum
#print axioms radMean_jensen
#print axioms radMean_moment_le
#print axioms sum_rpow_subadditive
#print axioms rad_scalar_small_moment
#print axioms rad_lp_type_small
end APSS
