module
public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

public section
open scoped BigOperators

namespace APSS
/-- The weighted Jensen step for absolute powers. -/
theorem weighted_abs_rpow_jensen {ι : Type*} [Fintype ι]
    (μ z : ι → ℝ) (p : ℝ) (hp : 1 ≤ p)
    (hμ : ∀ i, 0 ≤ μ i) (hm : ∑ i, μ i = 1) :
    |∑ i, μ i * z i|^p ≤ ∑ i, μ i * |z i|^p := by
  have h₁ : |∑ i, μ i * z i| ≤ ∑ i, μ i * |z i| := by
    calc
      _ ≤ ∑ i, |μ i * z i| := Finset.abs_sum_le_sum_abs _ _
      _ = _ := by simp only [abs_mul, abs_of_nonneg (hμ _)]
  exact (Real.rpow_le_rpow (abs_nonneg _) h₁ (by linarith)).trans
    (Real.rpow_arith_mean_le_arith_mean_rpow Finset.univ μ (fun i => |z i|)
      (fun i _ => hμ i) hm (fun i _ => abs_nonneg _) hp)

/-- Jensen's moment comparison for arbitrary nonnegative probability weights.
It covers fractional powers and needs no separate concavity development. -/
theorem weighted_abs_moment_le {ι : Type*} [Fintype ι] (μ z : ι → ℝ)
    (b c : ℝ) (hb : 0 < b) (hbc : b ≤ c) (hμ : ∀ i, 0 ≤ μ i)
    (hm : ∑ i, μ i = 1) :
    (∑ i, μ i * |z i|^b) ≤ (∑ i, μ i * |z i|^c)^(b/c) := by
  have hc : 0 < c := lt_of_lt_of_le hb hbc
  have hc' : 1 ≤ c/b := (le_div_iff₀ hb).2 (by simpa using hbc)
  have H := Real.rpow_arith_mean_le_arith_mean_rpow Finset.univ μ
    (fun i => |z i|^b) (fun i _ => hμ i) hm
    (fun i _ => Real.rpow_nonneg (abs_nonneg _) _) hc'
  have he (i : ι) : (|z i|^b)^(c/b) = |z i|^c := by
    rw [← Real.rpow_mul (abs_nonneg _)]
    congr 1
    field_simp
  simp_rw [he] at H
  have hn : 0 ≤ ∑ i, μ i * |z i|^b :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hμ i) (Real.rpow_nonneg (abs_nonneg _) _)
  have hh := Real.rpow_le_rpow (Real.rpow_nonneg hn _) H (by positivity : 0 ≤ b/c)
  rw [← Real.rpow_mul hn] at hh
  have he' : (c/b)*(b/c) = 1 := by field_simp
  rwa [he', Real.rpow_one] at hh

/-- Weighted Hölder inequality, allowing zero weights and real exponents. -/
theorem weighted_holder_power {ι : Type*} [Fintype ι] (μ f g : ι → ℝ)
    {a v c : ℝ} (hc : 0 < c) (h : v.HolderTriple a c) (hμ : ∀ i, 0 ≤ μ i) :
    (∑ i, μ i * |f i * g i|^c) ≤
      (∑ i, μ i * |f i|^v)^(c/v) * (∑ i, μ i * |g i|^a)^(c/a) := by
  let F : ι → ℝ := fun i => μ i^(1/v) * |f i|
  let G : ι → ℝ := fun i => μ i^(1/a) * |g i|
  have hF (i : ι) : 0 ≤ F i := mul_nonneg (Real.rpow_nonneg (hμ i) _) (abs_nonneg _)
  have hG (i : ι) : 0 ≤ G i := mul_nonneg (Real.rpow_nonneg (hμ i) _) (abs_nonneg _)
  have H := Real.Lr_rpow_le_Lp_mul_Lq_of_nonneg Finset.univ
    (f := F) (g := G) h (fun i _ => hF i) (fun i _ => hG i)
  have heF (i : ι) : (F i)^v = μ i * |f i|^v := by
    dsimp [F]
    rw [Real.mul_rpow (Real.rpow_nonneg (hμ i) _) (abs_nonneg _),
      ← Real.rpow_mul (hμ i), one_div_mul_cancel h.left_pos.ne', Real.rpow_one]
  have heG (i : ι) : (G i)^a = μ i * |g i|^a := by
    dsimp [G]
    rw [Real.mul_rpow (Real.rpow_nonneg (hμ i) _) (abs_nonneg _),
      ← Real.rpow_mul (hμ i), one_div_mul_cancel h.right_pos.ne', Real.rpow_one]
  have he (i : ι) : (F i * G i)^c = μ i * |f i * g i|^c := by
    dsimp [F,G]
    have hh : 1/v + 1/a = 1/c := by simpa only [one_div] using h.inv_add_inv_eq_inv
    have he' : μ i^(1/v) * |f i| * (μ i^(1/a) * |g i|) =
        μ i^(1/v + 1/a) * (|f i| * |g i|) := by
      rw [Real.rpow_add_of_nonneg (hμ i) (one_div_pos.mpr h.left_pos).le (one_div_pos.mpr h.right_pos).le]
      ring
    rw [he', hh, Real.mul_rpow (Real.rpow_nonneg (hμ i) _) (mul_nonneg (abs_nonneg _) (abs_nonneg _)),
      ← Real.rpow_mul (hμ i), one_div_mul_cancel hc.ne', Real.rpow_one, abs_mul]
  simpa only [he, heF, heG] using H

/-- Two weighted Jensen steps (equation (positive)), in the formulation
with row sums `ν`. Rows of zero mass are permitted. -/
theorem weighted_row_collapse {ι κ : Type*} [Fintype ι] [Fintype κ]
    (π : ι → κ → ℝ) (ν : ι → ℝ) (z : ι → κ → ℝ)
    (b c : ℝ) (hb : 0 < b) (hc : 1 ≤ c) (hbc : b ≤ c)
    (hπ : ∀ i j, 0 ≤ π i j) (hrow : ∀ i, ∑ j, π i j = ν i) (hν : ∑ i, ν i = 1) :
    (∑ i, ν i * |∑ j, π i j / ν i * z i j|^b) ≤
      (∑ i, ∑ j, π i j * |z i j|^c)^(b/c) := by
  have hν₀ (i : ι) : 0 ≤ ν i := by rw [← hrow]; exact Finset.sum_nonneg fun j _ => hπ i j
  have h₁ (i : ι) : ν i * |∑ j, π i j/ν i*z i j|^c ≤ ∑ j, π i j*|z i j|^c := by
    by_cases hn : ν i = 0
    · rw [hn, zero_mul]
      exact Finset.sum_nonneg (fun j _ => mul_nonneg (hπ i j) (Real.rpow_nonneg (abs_nonneg _) _))
    · have H := weighted_abs_rpow_jensen (fun j => π i j/ν i) (z i) c hc
        (fun j => div_nonneg (hπ i j) (hν₀ i)) (by rw [← Finset.sum_div, hrow, div_self hn])
      have he : ν i * (∑ j, π i j/ν i*|z i j|^c) = ∑ j, π i j*|z i j|^c := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; field_simp
      exact (mul_le_mul_of_nonneg_left H (hν₀ i)).trans_eq he
  have h₂ := weighted_abs_moment_le ν (fun i => ∑ j,π i j/ν i*z i j) b c hb hbc hν₀ hν
  refine h₂.trans (Real.rpow_le_rpow ?_ (Finset.sum_le_sum fun i _ => h₁ i) (by positivity : 0 ≤ b/c))
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hν₀ i) (Real.rpow_nonneg (abs_nonneg _) _)

/-- The positive-matrix multiplier estimate, conditional only on the row and
column marginals of a probability weight. This isolates the variational
step (the existence of such weights) from the subsequent norm estimate. -/
theorem weighted_multiplier_power {ι κ : Type*} [Fintype ι] [Fintype κ]
    (π : ι → κ → ℝ) (ν : ι → ℝ) (x f : κ → ℝ) (z : ι → κ → ℝ)
    (a v b c : ℝ) (hb : 0 < b) (hc : 1 ≤ c) (hbc : b ≤ c)
    (hh : v.HolderTriple a c)
    (hπ : ∀ i j, 0 ≤ π i j) (hrow : ∀ i, ∑ j, π i j = ν i)
    (hcol : ∀ j, ∑ i, π i j = |x j|^a) (hν : ∑ i, ν i = 1) :
    (∑ i, ν i * |∑ j, π i j / ν i * (z i j*f j)|^b) ≤
      (∑ i, ∑ j, π i j * |z i j|^v)^(b/v) * (∑ j, |x j*f j|^a)^(b/a) := by
  have hc' : 0 < c := by linarith
  have H := weighted_row_collapse π ν (fun i j => z i j*f j) b c hb hc hbc hπ hrow hν
  have Hh := weighted_holder_power (fun ij : ι × κ => π ij.1 ij.2)
    (fun ij => z ij.1 ij.2) (fun ij => f ij.2) hc' hh (fun ij => hπ ij.1 ij.2)
  simp only [Fintype.sum_prod_type] at Hh
  have hcol' : (∑ i, ∑ j, π i j * |f j|^a) = ∑ j, |x j*f j|^a := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro j _
    rw [← Finset.sum_mul, hcol, abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
  rw [hcol'] at Hh
  have hnn : 0 ≤ ∑ i, ∑ j, π i j * |z i j*f j|^c :=
    Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => mul_nonneg (hπ i j) (Real.rpow_nonneg (abs_nonneg _) _)))
  have hz : 0 ≤ ∑ i, ∑ j, π i j * |z i j|^v :=
    Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => mul_nonneg (hπ i j) (Real.rpow_nonneg (abs_nonneg _) _)))
  have hf : 0 ≤ ∑ j, |x j*f j|^a := Finset.sum_nonneg (fun j _ => Real.rpow_nonneg (abs_nonneg _) _)
  refine H.trans ((Real.rpow_le_rpow hnn Hh (by positivity : 0 ≤ b/c)).trans_eq ?_)
  rw [Real.mul_rpow (Real.rpow_nonneg hz _) (Real.rpow_nonneg hf _), ← Real.rpow_mul hz, ← Real.rpow_mul hf]
  have hv' : (c/v)*(b/c) = b/v := by field_simp
  have ha' : (c/a)*(b/c) = b/a := by field_simp
  rw [hv',ha']

/-- Construct the weights from a normalized positive extremizer and verify
both marginals. Only the stationarity identity is assumed here. -/
theorem positive_marginals {ι κ : Type*} [Fintype ι] [Fintype κ]
    (B : ι → κ → ℝ) (x : κ → ℝ) (y : ι → ℝ) (a b : ℝ)
    (hB : ∀ i j, 0 ≤ B i j) (hx : ∀ j, 0 < x j) (hy : ∀ i, 0 < y i)
    (hBx : ∀ i, ∑ j, B i j * x j = y i)
    (hstationary : ∀ j, ∑ i, B i j * y i^(b-1) = x j^(a-1)) :
    (∀ i j, 0 ≤ B i j * x j * y i^(b-1)) ∧
    (∀ i, ∑ j, B i j * x j * y i^(b-1) = y i^b) ∧
    (∀ j, ∑ i, B i j * x j * y i^(b-1) = |x j|^a) := by
  refine ⟨fun i j => mul_nonneg (mul_nonneg (hB i j) (hx j).le)
    (Real.rpow_nonneg (hy i).le _), ?_, ?_⟩
  · intro i
    rw [← Finset.sum_mul, hBx, mul_comm, ← Real.rpow_add_one (hy i).ne']
    congr 1
    ring
  · intro j
    calc
      _ = (∑ i, B i j * y i^(b-1)) * x j := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = |x j|^a := by
        rw [hstationary, abs_of_pos (hx j), ← Real.rpow_add_one (hx j).ne']
        congr 1
        ring

/-- The concrete finite-exponent matrix inequality, given a strictly positive
normalized extremizing vector satisfying the stationarity condition. -/
theorem positive_matrix_power {ι κ : Type*} [Fintype ι] [Fintype κ]
    (B Z : ι → κ → ℝ) (x w : κ → ℝ) (y : ι → ℝ) (a v b c : ℝ)
    (hb : 0 < b) (hc : 1 ≤ c) (hbc : b ≤ c) (hh : v.HolderTriple a c)
    (hB : ∀ i j, 0 ≤ B i j) (hx : ∀ j, 0 < x j) (hy : ∀ i, 0 < y i)
    (hBx : ∀ i, ∑ j, B i j*x j = y i)
    (hn : ∑ i, y i^b = 1)
    (hs : ∀ j, ∑ i, B i j * y i^(b-1) = x j^(a-1)) :
    (∑ i, |∑ j, B i j * Z i j * w j|^b) ≤
      (∑ i, ∑ j, B i j*x j*y i^(b-1)*|Z i j|^v)^(b/v) *
      (∑ j, |w j|^a)^(b/a) := by
  obtain ⟨hπ, hrow, hcol⟩ := positive_marginals B x y a b hB hx hy hBx hs
  have H := weighted_multiplier_power (fun i j => B i j*x j*y i^(b-1))
    (fun i => y i^b) x (fun j => w j/x j) Z a v b c hb hc hbc hh hπ hrow hcol hn
  have hw (j : κ) : x j*(w j/x j) = w j := by field_simp [(hx j).ne']
  simp only [hw] at H
  have he (i : ι) :
      y i^b * |∑ j, B i j*x j*y i^(b-1)/y i^b*(Z i j*(w j/x j))|^b =
      |∑ j, B i j*Z i j*w j|^b := by
    have he' (j : κ) : B i j*x j*y i^(b-1)/y i^b*(Z i j*(w j/x j)) =
        (B i j*Z i j*w j)/y i := by
      rw [Real.rpow_sub_one (hy i).ne']
      field_simp [(Real.rpow_pos_of_pos (hy i) b).ne', (hy i).ne', (hx j).ne']
    simp_rw [he', ← Finset.sum_div, abs_div, abs_of_pos (hy i)]
    rw [Real.div_rpow (abs_nonneg _) (hy i).le]
    field_simp [(Real.rpow_pos_of_pos (hy i) b).ne']
  simpa only [he] using H

/-- The endpoint a = infinity, with a unit vector bounded in each coordinate. -/
theorem weighted_multiplier_power_infty {ι κ : Type*} [Fintype ι] [Fintype κ]
    (π : ι → κ → ℝ) (ν : ι → ℝ) (f : κ → ℝ) (z : ι → κ → ℝ)
    (b c : ℝ) (hb : 0 < b) (hc : 1 ≤ c) (hbc : b ≤ c)
    (hπ : ∀ i j, 0 ≤ π i j) (hrow : ∀ i, ∑ j, π i j = ν i)
    (hν : ∑ i, ν i = 1) (hf : ∀ j, |f j| ≤ 1) :
    (∑ i, ν i * |∑ j, π i j / ν i * (z i j*f j)|^b) ≤
      (∑ i, ∑ j, π i j * |z i j|^c)^(b/c) := by
  refine (weighted_row_collapse π ν (fun i j => z i j*f j) b c hb hc hbc hπ hrow hν).trans ?_
  apply Real.rpow_le_rpow
    (Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ =>
      mul_nonneg (hπ i j) (Real.rpow_nonneg (abs_nonneg _) _))))
    _ (by positivity)
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  apply mul_le_mul_of_nonneg_left _ (hπ i j)
  apply Real.rpow_le_rpow (abs_nonneg _) _ (by linarith)
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (hf j)

#print axioms positive_marginals
#print axioms positive_matrix_power
#print axioms weighted_multiplier_power_infty
#print axioms weighted_abs_rpow_jensen
#print axioms weighted_abs_moment_le
#print axioms weighted_holder_power
#print axioms weighted_row_collapse
#print axioms weighted_multiplier_power
end APSS
