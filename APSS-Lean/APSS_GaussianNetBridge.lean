module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public section
open scoped BigOperators
namespace APSS

/-- The row/column count for a dyadic modulus band (uniform lemma). -/
theorem dyadic_nonzero_card {ι : Type*} [Fintype ι] (b : ι → ℝ) (s u : ℝ)
    (hs : 0 < s) (hband : ∀ i, b i ≠ 0 → Real.exp (-2*u) ≤ |b i|)
    (hsum : ∑ i, |b i|^s ≤ 1) :
    ((Finset.univ.filter fun i => b i ≠ 0).card : ℝ) ≤ Real.exp (2*s*u) := by
  classical
  let S := Finset.univ.filter fun i => b i ≠ 0
  have hb : ∀ i ∈ S, Real.exp (-2*u*s) ≤ |b i|^s := by
    intro i hi
    rw [Real.exp_mul]
    exact Real.rpow_le_rpow (Real.exp_pos _).le (hband i ((Finset.mem_filter.mp hi).2)) hs.le
  have h := (Finset.sum_le_sum hb).trans ((Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.filter_subset _ _) (fun i _ _ => Real.rpow_nonneg (abs_nonneg _) _)).trans hsum)
  simp only [Finset.sum_const, nsmul_eq_mul] at h
  have hpos : 0 < Real.exp (-2*u*s) := Real.exp_pos _
  calc
    (S.card : ℝ) ≤ 1 / Real.exp (-2*u*s) := (le_div_iff₀ hpos).mpr h
    _ = _ := by rw [one_div, ← Real.exp_neg]; congr 1; ring

/-- Uniform Euclidean column energy estimate after retaining small entries. -/
theorem small_entries_column_energy {ι : Type*} [Fintype ι]
    (b : ι → ℝ) (q u : ℝ) (hq0 : 0 < q) (hq2 : q < 2)
    (hb : ∀ i, |b i| ≤ Real.exp (-u)) (hs : ∑ i, |b i|^q ≤ 1) :
    ∑ i, (b i)^2 ≤ Real.exp (-(2-q)*u) := by
  have he (i : ι) : (b i)^2 = |b i|^q * |b i|^(2-q) := by
    rw [← Real.rpow_add_of_nonneg (abs_nonneg _) hq0.le (by linarith : 0 ≤ 2-q)]
    rw [show q+(2-q)=2 by ring, Real.rpow_two, sq_abs]
  have hp : 0 ≤ 2-q := by linarith
  have hcap (i : ι) : |b i|^(2-q) ≤ Real.exp (-(2-q)*u) := by
    have h := Real.rpow_le_rpow (abs_nonneg _) (hb i) hp
    rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp] at h
    convert h using 1; congr 1; ring
  calc
    _ ≤ ∑ i, |b i|^q * Real.exp (-(2-q)*u) := by
      apply Finset.sum_le_sum; intro i _
      rw [he]
      exact mul_le_mul_of_nonneg_left (hcap i) (Real.rpow_nonneg (abs_nonneg _) _)
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      exact mul_le_of_le_one_left (Real.exp_pos _).le hs

/-- The truncated-ball variance estimate, with arbitrary coordinate cap R and
column-energy bound C.  It is the first two inequalities preceding (lip) in V68. -/
theorem capped_bilinear_energy {ι κ : Type*} [Fintype ι] [Fintype κ]
    (B : ι → κ → ℝ) (x : κ → ℝ) (y : ι → ℝ) (p v R C : ℝ)
    (hp : 0 < p) (hp2 : p < 2) (hv : 0 < v) (hR : 0 < R)
    (hC : 0 ≤ C) (hx : ∑ j, |x j|^p ≤ 1)
    (hxc : ∀ j, |x j|^p ≤ R) (hyc : ∀ i, |y i|^v ≤ R)
    (hcol : ∀ j, ∑ i, (B i j)^2 ≤ C) :
    (∑ i, ∑ j, (B i j)^2 * (x j)^2 * (y i)^2) ≤ C * R^((2-p)/p+2/v) := by
  let a := (2-p)/p
  let b := 2/v
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hxp (j : κ) : (x j)^2 ≤ |x j|^p * R^a := by
    have hcap := Real.rpow_le_rpow (Real.rpow_nonneg (abs_nonneg (x j)) p) (hxc j) ha
    rw [← Real.rpow_mul (abs_nonneg (x j))] at hcap
    have heq : p*a = 2-p := by dsimp [a]; field_simp
    rw [heq] at hcap
    calc
      _ = |x j|^p * |x j|^(2-p) := by
        rw [← Real.rpow_add_of_nonneg (abs_nonneg _) hp.le (by linarith : 0 ≤ 2-p)]
        rw [show p+(2-p)=2 by ring, Real.rpow_two, sq_abs]
      _ ≤ _ := mul_le_mul_of_nonneg_left hcap (Real.rpow_nonneg (abs_nonneg _) _)
  have hx2 : ∑ j, (x j)^2 ≤ R^a := by
    calc
      _ ≤ ∑ j, |x j|^p * R^a := Finset.sum_le_sum fun j _ => hxp j
      _ ≤ _ := by rw [← Finset.sum_mul]; exact mul_le_of_le_one_left (Real.rpow_nonneg hR.le _) hx
  have hyp (i : ι) : (y i)^2 ≤ R^b := by
    have hcap := Real.rpow_le_rpow (Real.rpow_nonneg (abs_nonneg (y i)) v) (hyc i) hb
    rw [← Real.rpow_mul (abs_nonneg (y i))] at hcap
    have heq : v*b = 2 := by dsimp [b]; field_simp
    rw [heq, Real.rpow_two, sq_abs] at hcap
    exact hcap
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ j, C * ((x j)^2 * R^b) := by
      apply Finset.sum_le_sum
      intro j _
      calc
        _ ≤ ∑ i, (B i j)^2 * (x j)^2 * R^b :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hyp i) (by positivity)
        _ = (∑ i, (B i j)^2) * ((x j)^2 * R^b) := by simp_rw [mul_assoc, ← Finset.sum_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right (hcol j) (by positivity)
    _ = C * ((∑ j, (x j)^2) * R^b) := by rw [← Finset.mul_sum, ← Finset.sum_mul]
    _ ≤ C * (R^a * R^b) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hx2 (Real.rpow_nonneg hR.le _)) hC
    _ = _ := by rw [← Real.rpow_add hR]

/-- The squared Lipschitz scale of truncated tests in the uniform estimate.
This isolates the scalar simplification with R = exp(theta*u/2). -/
theorem truncated_scale_square (θ u h ρ : ℝ) (hθu : 0 ≤ θ*u) (hh : 1 ≤ h)
    (hρ : 1/2 ≤ ρ) (hρ' : ρ ≤ 1) :
    Real.exp (-2*θ*u) * (Real.exp (θ*u/2)/h)^(2*ρ) ≤
      Real.exp (-θ*u)/h := by
  have hh' : 0 < h := by linarith
  have he := Real.exp_pos (θ*u/2)
  rw [Real.div_rpow he.le hh'.le]
  have hnum : Real.exp (θ*u/2)^(2*ρ) ≤ Real.exp (θ*u) := by
    rw [Real.rpow_def_of_pos he, Real.log_exp]
    apply Real.exp_le_exp.mpr
    nlinarith
  have hden : h ≤ h^(2*ρ) := by
    calc
      h = h^(1:ℝ) := (Real.rpow_one h).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hh (by linarith)
  have hstep := div_le_div_of_nonneg_left (Real.exp_pos (θ*u)).le hh' hden
  calc
    _ ≤ Real.exp (-2*θ*u) * (Real.exp (θ*u)/h^(2*ρ)) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hnum (Real.rpow_nonneg hh'.le _)) (Real.exp_pos _).le
    _ ≤ Real.exp (-2*θ*u) * (Real.exp (θ*u)/h) := mul_le_mul_of_nonneg_left hstep (Real.exp_pos _).le
    _ = _ := by rw [← mul_div_assoc, ← Real.exp_add]; congr 1; ring

/-- Rank estimate converting a level-wise exponential cardinality bound into the
uniform parameter of the ranked Gaussian maximal inequality. -/
theorem ranked_level_scale (j h L C σ E : ℝ) (hj : 0 ≤ j)
    (hh : 1 ≤ h) (hL : 0 < L) (hC : 0 ≤ C)
    (hcard : j ≤ h*Real.exp (L+C*h)) (hσ : σ^2 ≤ 1/L)
    (hσh : h*σ^2 ≤ E) :
    σ^2 * Real.log (j+1) ≤ 1 + (C+1)*E := by
  have hh' : 0 < h := by linarith
  have he : 1 ≤ Real.exp (L+C*h) := Real.one_le_exp (by positivity)
  have hj1 : j+1 ≤ 2*h*Real.exp (L+C*h) := by nlinarith
  have hlog := Real.log_le_log (by linarith : 0 < j+1) hj1
  rw [Real.log_mul (by positivity : 2*h ≠ 0) (Real.exp_pos _).ne', Real.log_exp] at hlog
  rw [Real.log_mul (by norm_num : (2:ℝ) ≠ 0) hh'.ne'] at hlog
  have hlog2 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
  have hlogh := Real.log_le_sub_one_of_pos hh'
  have hlog' : Real.log (j+1) ≤ L + (C+1)*h := by linarith
  have hσL : σ^2 * L ≤ 1 := by
    exact (le_div_iff₀ hL).mp hσ
  calc
    _ ≤ σ^2*(L+(C+1)*h) := mul_le_mul_of_nonneg_left hlog' (sq_nonneg σ)
    _ = σ^2*L + (C+1)*(h*σ^2) := by ring
    _ ≤ _ := add_le_add hσL (mul_le_mul_of_nonneg_left hσh (by linarith))

/-- Direct matrix estimate for the actual cap exp(theta*u/2)/h in the
uniform lemma, in squared form ready for the Gaussian Lipschitz theorem. -/
theorem truncated_matrix_energy {ι κ : Type*} [Fintype ι] [Fintype κ]
    (B : ι → κ → ℝ) (x : κ → ℝ) (y : ι → ℝ) (p v θ u h : ℝ)
    (hp : 0 < p) (hp2 : p < 2) (hv : 0 < v)
    (hθu : 0 ≤ θ*u) (hh : 1 ≤ h) (hρ : 1 ≤ 1/p+1/v)
    (hρ' : 1/p+1/v ≤ 3/2) (hx : ∑ j, |x j|^p ≤ 1)
    (hxc : ∀ j, |x j|^p ≤ Real.exp (θ*u/2)/h)
    (hyc : ∀ i, |y i|^v ≤ Real.exp (θ*u/2)/h)
    (hcol : ∀ j, ∑ i, (B i j)^2 ≤ Real.exp (-2*θ*u)) :
    (∑ i, ∑ j, (B i j)^2 * (x j)^2 * (y i)^2) ≤ Real.exp (-θ*u)/h := by
  let ρ := 1/p+1/v-1/2
  have hr : (2-p)/p+2/v = 2*ρ := by
    dsimp [ρ]
    field_simp; ring
  have hcap := capped_bilinear_energy B x y p v (Real.exp (θ*u/2)/h)
    (Real.exp (-2*θ*u)) hp hp2 hv (by positivity) (Real.exp_pos _).le hx hxc hyc hcol
  rw [hr] at hcap
  exact hcap.trans (truncated_scale_square θ u h ρ hθu hh (by dsimp [ρ]; linarith)
    (by dsimp [ρ]; linarith))

end APSS

#print axioms APSS.dyadic_nonzero_card
#print axioms APSS.small_entries_column_energy
#print axioms APSS.capped_bilinear_energy
#print axioms APSS.truncated_scale_square
#print axioms APSS.ranked_level_scale

#print axioms APSS.truncated_matrix_energy
