import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic

/-! Actual finite product probabilities and bounded differences. The
variance tensorization is elementary, by splitting off the first
coordinate and the law of total variance for finite sums. -/
open scoped BigOperators
namespace FarmerJohnson.Sampling

noncomputable section

variable {A W : Type*} [Fintype A] [Fintype W]

def expect (μ f : A → ℝ) : ℝ := ∑ a, μ a * f a

def variance (μ f : A → ℝ) : ℝ :=
  expect μ (fun a => (f a - expect μ f)^2)

theorem expect_const (μ : A → ℝ) (hμ : ∑ a, μ a = 1) (c : ℝ) :
    expect μ (fun _ => c) = c := by
  unfold expect
  rw [← Finset.sum_mul, hμ, one_mul]

theorem expect_add (μ f g : A → ℝ) :
    expect μ (fun a => f a+g a) = expect μ f+expect μ g := by
  unfold expect
  simp_rw [mul_add, Finset.sum_add_distrib]

theorem expect_sub (μ f g : A → ℝ) :
    expect μ (fun a => f a-g a) = expect μ f-expect μ g := by
  unfold expect
  simp_rw [mul_sub, Finset.sum_sub_distrib]

theorem expect_mul_left (μ f : A → ℝ) (c : ℝ) :
    expect μ (fun a => c*f a) = c*expect μ f := by
  unfold expect
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  ring

theorem expect_mono (μ f g : A → ℝ) (hμ : ∀ a, 0 ≤ μ a)
    (h : ∀ a, f a ≤ g a) : expect μ f ≤ expect μ g :=
  Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (h a) (hμ a)

/-- Expectations preserve a common pointwise oscillation bound. -/
theorem expect_abs_sub_le (μ f g : A → ℝ) (hμ : ∀ a, 0 ≤ μ a)
    (hsum : ∑ a, μ a = 1) (c : ℝ) (h : ∀ a, |f a-g a| ≤ c) :
    |expect μ f-expect μ g| ≤ c := by
  rw [← expect_sub]
  apply abs_le.mpr
  constructor
  · rw [← expect_const μ hsum (-c)]
    exact expect_mono μ _ _ hμ (fun a => (abs_le.mp (h a)).1)
  · rw [← expect_const μ hsum c]
    exact expect_mono μ _ _ hμ (fun a => (abs_le.mp (h a)).2)

/-- If all values differ by at most c, each differs from their mean by
at most c. This does not require uniform weights. -/
theorem abs_sub_mean_le (μ f : A → ℝ) (hμ : ∀ a, 0 ≤ μ a)
    (hsum : ∑ a, μ a = 1) (c : ℝ) (h : ∀ a b, |f a-f b| ≤ c) (a : A) :
    |f a-expect μ f| ≤ c := by
  have H := expect_abs_sub_le μ (fun _ => f a) f hμ hsum c (h a)
  rwa [expect_const μ hsum] at H

theorem variance_le_oscillation_sq (μ f : A → ℝ) (hμ : ∀ a, 0 ≤ μ a)
    (hsum : ∑ a, μ a = 1) (c : ℝ) (hc : 0 ≤ c)
    (h : ∀ a b, |f a-f b| ≤ c) : variance μ f ≤ c^2 := by
  unfold variance
  rw [← expect_const μ hsum (c^2)]
  apply expect_mono μ _ _ hμ
  intro a
  exact sq_le_sq.mpr (by simpa only [abs_of_nonneg hc] using abs_sub_mean_le μ f hμ hsum c h a)

/-- The mean-square identity, by direct finite algebra. -/
theorem variance_eq_mean_sq_sub (μ f : A → ℝ) (hsum : ∑ a, μ a = 1) :
    variance μ f = expect μ (fun a => (f a)^2) - (expect μ f)^2 := by
  unfold variance
  calc
    _ = expect μ (fun a => ((f a)^2 - (2*expect μ f)*f a) + (expect μ f)^2) := by
      apply congrArg (expect μ)
      funext a
      ring
    _ = _ := by
      rw [expect_add, expect_sub, expect_mul_left, expect_const μ hsum]
      ring

/-- Genuine probability mass on the Cartesian power. -/
def tupleMass (μ : W → ℝ) {n : ℕ} (u : Fin n → W) : ℝ :=
  ∏ i, μ (u i)

def productMean (μ : W → ℝ) {n : ℕ} (g : (Fin n → W) → ℝ) : ℝ :=
  expect (tupleMass μ) g

def productVariance (μ : W → ℝ) {n : ℕ} (g : (Fin n → W) → ℝ) : ℝ :=
  variance (tupleMass μ) g

omit [Fintype W] in
theorem tupleMass_nonneg (μ : W → ℝ) (hμ : ∀ a, 0 ≤ μ a) {n : ℕ} (u : Fin n → W) :
    0 ≤ tupleMass μ u :=
  Finset.prod_nonneg (fun i _ => hμ (u i))

theorem productMean_zero (μ : W → ℝ) (g : (Fin 0 → W) → ℝ) :
    productMean μ g = g Fin.elim0 := by
  classical
  unfold productMean expect
  rw [Finset.sum_eq_single (Fin.elim0 : Fin 0 → W)]
  · simp [tupleMass]
  · intro u _ hne
    exact (hne (funext fun i => Fin.elim0 i)).elim
  · intro h
    exact (h (Finset.mem_univ _)).elim

/-- Fubini identity for a product distribution, splitting the first
coordinate by the actual tuple equivalence. -/
theorem productMean_succ (μ : W → ℝ) {n : ℕ} (g : (Fin (n+1) → W) → ℝ) :
    productMean μ g = expect μ (fun a => productMean μ (fun u => g (Fin.cons a u))) := by
  classical
  unfold productMean expect
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => W)).sum_comp
    (fun u => tupleMass μ u * g u)]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  change tupleMass μ (Fin.cons a u) * g (Fin.cons a u) =
    μ a * (tupleMass μ u * g (Fin.cons a u))
  unfold tupleMass
  rw [Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, mul_assoc]

/-- The product mass is normalized, including the empty product. -/
theorem tupleMass_sum_one (μ : W → ℝ) (hsum : ∑ a, μ a = 1) (n : ℕ) :
    ∑ u : Fin n → W, tupleMass μ u = 1 := by
  have H : productMean μ (fun _ : Fin n → W => 1) = 1 := by
    induction n with
    | zero => rw [productMean_zero]
    | succ n ih =>
      rw [productMean_succ]
      simp only [ih, expect_const μ hsum]
  simpa only [productMean, expect, mul_one] using H

theorem productVariance_eq (μ : W → ℝ) (hsum : ∑ a, μ a = 1)
    {n : ℕ} (g : (Fin n → W) → ℝ) :
    productVariance μ g = productMean μ (fun u => (g u)^2) - (productMean μ g)^2 :=
  variance_eq_mean_sq_sub _ _ (tupleMass_sum_one μ hsum n)

theorem productVariance_zero (μ : W → ℝ) (g : (Fin 0 → W) → ℝ) :
    productVariance μ g = 0 := by
  change productMean μ (fun u => (g u-productMean μ g)^2) = 0
  rw [productMean_zero, productMean_zero]
  ring

/-- Elementary law of total variance, with a first-coordinate atom and
the conditional product distribution on the remaining coordinates. -/
theorem productVariance_succ (μ : W → ℝ) (hsum : ∑ a, μ a = 1)
    {n : ℕ} (g : (Fin (n+1) → W) → ℝ) :
    productVariance μ g =
      expect μ (fun a => productVariance μ (fun u => g (Fin.cons a u))) +
      variance μ (fun a => productMean μ (fun u => g (Fin.cons a u))) := by
  rw [productVariance_eq μ hsum, productMean_succ, productMean_succ,
    variance_eq_mean_sq_sub _ _ hsum]
  simp only [productVariance_eq μ hsum, expect_sub]
  ring

/-- Each single-coordinate change alters g by at most c. -/
def CoordBound {n : ℕ} (g : (Fin n → W) → ℝ) (c : ℝ) : Prop :=
  ∀ i (u v : Fin n → W), (∀ j, j ≠ i → u j = v j) → |g u-g v| ≤ c

omit [Fintype W] in
theorem coordBound_tail {n : ℕ} (g : (Fin (n+1) → W) → ℝ) (c : ℝ)
    (h : CoordBound g c) (a : W) : CoordBound (fun u => g (Fin.cons a u)) c := by
  intro i u v huv
  apply h i.succ
  intro j hj
  revert hj
  refine Fin.cases ?_ (fun k => ?_) j
  · intro _
    simp
  · intro hj
    simp only [Fin.cons_succ]
    exact huv k (fun he => hj (congrArg Fin.succ he))

theorem coordBound_head_mean (μ : W → ℝ) (hμ : ∀ a, 0 ≤ μ a)
    (hsum : ∑ a, μ a = 1) {n : ℕ} (g : (Fin (n+1) → W) → ℝ) (c : ℝ)
    (h : CoordBound g c) (a b : W) :
    |productMean μ (fun u => g (Fin.cons a u)) -
      productMean μ (fun u => g (Fin.cons b u))| ≤ c := by
  apply expect_abs_sub_le _ _ _ (tupleMass_nonneg μ hμ) (tupleMass_sum_one μ hsum n)
  intro u
  apply h 0
  intro j hj
  revert hj
  refine Fin.cases ?_ (fun i => ?_) j
  · intro hne
    exact (hne rfl).elim
  · intro _
    simp

/-- Bounded differences inequality for the exact variance under any
finite iid distribution: n coordinates, each with oscillation at most c. -/
theorem productVariance_le (μ : W → ℝ) (hμ : ∀ a, 0 ≤ μ a)
    (hsum : ∑ a, μ a = 1) {n : ℕ} (g : (Fin n → W) → ℝ) (c : ℝ)
    (hc : 0 ≤ c) (h : CoordBound g c) : productVariance μ g ≤ (n:ℝ)*c^2 := by
  induction n with
  | zero =>
    rw [productVariance_zero]
    simp
  | succ n ih =>
    rw [productVariance_succ μ hsum]
    have ht : expect μ (fun a => productVariance μ (fun u => g (Fin.cons a u))) ≤
        (n:ℝ)*c^2 := by
      rw [← expect_const μ hsum ((n:ℝ)*c^2)]
      apply expect_mono μ _ _ hμ
      intro a
      exact ih (fun u => g (Fin.cons a u)) (coordBound_tail g c h a)
    have hh := variance_le_oscillation_sq μ
      (fun a => productMean μ (fun u => g (Fin.cons a u))) hμ hsum c hc
      (coordBound_head_mean μ hμ hsum g c h)
    rw [Nat.cast_succ]
    linarith

/-- The manuscript's variance bound B²/m for averaged coordinates. -/
theorem averaged_variance_le (μ : W → ℝ) (hμ : ∀ a, 0 ≤ μ a)
    (hsum : ∑ a, μ a = 1) {m : ℕ} (hm : 0 < m) (g : (Fin m → W) → ℝ)
    (B : ℝ) (hB : 0 ≤ B) (h : CoordBound g (B/(m:ℝ))) :
    productVariance μ g ≤ B^2/(m:ℝ) := by
  have hmR : 0 < (m:ℝ) := by exact_mod_cast hm
  have H := productVariance_le μ hμ hsum g (B/(m:ℝ)) (div_nonneg hB hmR.le) h
  calc
    _ ≤ (m:ℝ)*(B/(m:ℝ))^2 := H
    _ = _ := by
      field_simp [hmR.ne']
      ring

end
end FarmerJohnson.Sampling

#print axioms FarmerJohnson.Sampling.expect_const
#print axioms FarmerJohnson.Sampling.expect_add
#print axioms FarmerJohnson.Sampling.expect_sub
#print axioms FarmerJohnson.Sampling.expect_mul_left
#print axioms FarmerJohnson.Sampling.expect_mono
#print axioms FarmerJohnson.Sampling.expect_abs_sub_le
#print axioms FarmerJohnson.Sampling.abs_sub_mean_le
#print axioms FarmerJohnson.Sampling.variance_le_oscillation_sq
#print axioms FarmerJohnson.Sampling.variance_eq_mean_sq_sub
#print axioms FarmerJohnson.Sampling.tupleMass_nonneg
#print axioms FarmerJohnson.Sampling.productMean_zero
#print axioms FarmerJohnson.Sampling.productMean_succ
#print axioms FarmerJohnson.Sampling.tupleMass_sum_one
#print axioms FarmerJohnson.Sampling.productVariance_eq
#print axioms FarmerJohnson.Sampling.productVariance_zero
#print axioms FarmerJohnson.Sampling.productVariance_succ
#print axioms FarmerJohnson.Sampling.coordBound_tail
#print axioms FarmerJohnson.Sampling.coordBound_head_mean
#print axioms FarmerJohnson.Sampling.productVariance_le
#print axioms FarmerJohnson.Sampling.averaged_variance_le
