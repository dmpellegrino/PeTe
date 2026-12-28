import FarmerJohnson.SamplingMinkowski

/-! Coupling of genuine finite iid product laws and the admissibility
of the scalar mean function for the averaged metric. -/
open scoped BigOperators
namespace FarmerJohnson.Sampling

noncomputable section

variable {W : Type*} [Fintype W]

def fstTuple {n : ℕ} (u : Fin n → W × W) : Fin n → W := fun i => (u i).1
def sndTuple {n : ℕ} (u : Fin n → W × W) : Fin n → W := fun i => (u i).2

omit [Fintype W] in
theorem fstTuple_cons {n : ℕ} (a b : W) (u : Fin n → W × W) :
    fstTuple (Fin.cons (a,b) u) = Fin.cons a (fstTuple u) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [fstTuple]
  · simp [fstTuple]

omit [Fintype W] in
theorem sndTuple_cons {n : ℕ} (a b : W) (u : Fin n → W × W) :
    sndTuple (Fin.cons (a,b) u) = Fin.cons b (sndTuple u) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [sndTuple]
  · simp [sndTuple]

/-- Product coupling has exactly the first product marginal, proven
by product Fubini and the one-coordinate marginal identity. -/
theorem productMean_fst_marginal (γ : W × W → ℝ) (μ : W → ℝ)
    (hγ : ∀ a, ∑ b, γ (a,b) = μ a) {n : ℕ} (g : (Fin n → W) → ℝ) :
    productMean γ (fun u => g (fstTuple u)) = productMean μ g := by
  induction n with
  | zero =>
    rw [productMean_zero, productMean_zero]
    congr 1
    funext i
    exact Fin.elim0 i
  | succ n ih =>
    rw [productMean_succ, productMean_succ]
    unfold expect
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro a _
    calc
      _ = ∑ b, γ (a,b) * productMean μ (fun u => g (Fin.cons a u)) := by
        apply Finset.sum_congr rfl
        intro b _
        congr 1
        simp_rw [fstTuple_cons]
        exact ih (fun u => g (Fin.cons a u))
      _ = _ := by rw [← Finset.sum_mul, hγ]

/-- Similarly the exact second product marginal. -/
theorem productMean_snd_marginal (γ : W × W → ℝ) (ν : W → ℝ)
    (hγ : ∀ b, ∑ a, γ (a,b) = ν b) {n : ℕ} (g : (Fin n → W) → ℝ) :
    productMean γ (fun u => g (sndTuple u)) = productMean ν g := by
  induction n with
  | zero =>
    rw [productMean_zero, productMean_zero]
    congr 1
    funext i
    exact Fin.elim0 i
  | succ n ih =>
    rw [productMean_succ, productMean_succ]
    unfold expect
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro b _
    calc
      _ = ∑ a, γ (a,b) * productMean ν (fun u => g (Fin.cons b u)) := by
        apply Finset.sum_congr rfl
        intro a _
        congr 1
        simp_rw [sndTuple_cons]
        exact ih (fun u => g (Fin.cons b u))
      _ = _ := by rw [← Finset.sum_mul, hγ]

theorem productMean_const (μ : W → ℝ) (hsum : ∑ a, μ a = 1) (n : ℕ) (c : ℝ) :
    productMean μ (fun _ : Fin n → W => c) = c :=
  expect_const _ (tupleMass_sum_one μ hsum n) c

theorem productMean_add (μ : W → ℝ) {n : ℕ} (g h : (Fin n → W) → ℝ) :
    productMean μ (fun u => g u+h u) = productMean μ g+productMean μ h :=
  expect_add _ g h

theorem productMean_mul_left (μ : W → ℝ) {n : ℕ} (g : (Fin n → W) → ℝ) (c : ℝ) :
    productMean μ (fun u => c*g u) = c*productMean μ g :=
  expect_mul_left _ g c

/-- Expected sum of the coordinate costs is n times one expected
cost. No independence theorem is assumed: this is a finite identity. -/
theorem productMean_sum_coordinates (μ : W → ℝ) (hsum : ∑ a, μ a = 1)
    (f : W → ℝ) (n : ℕ) :
    productMean μ (fun u : Fin n → W => ∑ i, f (u i)) = (n:ℝ)*expect μ f := by
  induction n with
  | zero => rw [productMean_zero]; simp
  | succ n ih =>
    rw [productMean_succ]
    simp_rw [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, productMean_add,
      productMean_const μ hsum n, ih]
    rw [expect_add, expect_const μ hsum, Nat.cast_succ]
    ring

theorem productMean_average_coordinates (μ : W → ℝ) (hsum : ∑ a, μ a = 1)
    (f : W → ℝ) {n : ℕ} (hn : 0 < n) :
    productMean μ (fun u : Fin n → W => (∑ i, f (u i))/(n:ℝ)) = expect μ f := by
  simp_rw [div_eq_inv_mul, productMean_mul_left, productMean_sum_coordinates μ hsum]
  have hnR : (n:ℝ) ≠ 0 := by positivity
  rw [← mul_assoc, inv_mul_cancel₀ hnR, one_mul]

theorem expect_abs_sub_le_expect_abs {A : Type*} [Fintype A]
    (w f h : A → ℝ) (hw : ∀ a, 0 ≤ w a) :
    |expect w f-expect w h| ≤ expect w (fun a => |f a-h a|) := by
  unfold expect
  rw [← Finset.sum_sub_distrib]
  simp_rw [← mul_sub]
  calc
    _ ≤ ∑ a, |w a*(f a-h a)| := Finset.abs_sum_le_sum_abs _ _
    _ = _ := by simp_rw [abs_mul, abs_of_nonneg (hw _)]

/-- A coupling with expected cost at most D yields the same bound on
the difference of the sampled scalar means, uniformly in m. -/
theorem productMean_coupling_le (γ : W × W → ℝ) (hγ : ∀ a, 0 ≤ γ a)
    (μ ν : W → ℝ) (hμ : ∀ a, ∑ b, γ (a,b) = μ a)
    (hν : ∀ b, ∑ a, γ (a,b) = ν b) (hsum : ∑ a, μ a = 1)
    (d : W → W → ℝ) (D : ℝ) (hD : expect γ (fun ab => d ab.1 ab.2) ≤ D)
    {m : ℕ} (hm : 0 < m) (g : (Fin m → W) → ℝ)
    (hg : ∀ u v, |g u-g v| ≤ averagedDist d u v) :
    |productMean μ g-productMean ν g| ≤ D := by
  have hγsum : ∑ ab, γ ab = 1 := by
    rw [Fintype.sum_prod_type]
    simp_rw [hμ]
    exact hsum
  rw [← productMean_fst_marginal γ μ hμ g, ← productMean_snd_marginal γ ν hν g]
  calc
    _ ≤ productMean γ (fun u => |g (fstTuple u)-g (sndTuple u)|) :=
      expect_abs_sub_le_expect_abs _ _ _ (tupleMass_nonneg γ hγ)
    _ ≤ productMean γ (fun u => averagedDist d (fstTuple u) (sndTuple u)) :=
      expect_mono _ _ _ (tupleMass_nonneg γ hγ) (fun u => hg _ _)
    _ = expect γ (fun ab => d ab.1 ab.2) :=
      productMean_average_coordinates γ hγsum (fun ab => d ab.1 ab.2) hm
    _ ≤ D := hD

/-- Scalar means of sampled contractions are themselves contractions on
the label space if there is a coupling at each pair of labels. -/
theorem sampling_mean_contraction {S : Type*}
    (r : S → S → ℝ) (μ : S → W → ℝ) (hsum : ∀ x, ∑ a, μ x a = 1)
    (d : W → W → ℝ)
    (hcouple : ∀ x y, ∃ γ : W × W → ℝ, (∀ a, 0 ≤ γ a) ∧
      (∀ a, ∑ b, γ (a,b) = μ x a) ∧ (∀ b, ∑ a, γ (a,b) = μ y b) ∧
      expect γ (fun ab => d ab.1 ab.2) ≤ r x y)
    {m : ℕ} (hm : 0 < m) (g : (Fin m → W) → ℝ)
    (hg : ∀ u v, |g u-g v| ≤ averagedDist d u v) :
    ∀ x y, |productMean (μ x) g-productMean (μ y) g| ≤ r x y := by
  intro x y
  obtain ⟨γ,hγ,hx,hy,hcost⟩ := hcouple x y
  exact productMean_coupling_le γ hγ (μ x) (μ y) hx hy (hsum x) d (r x y) hcost hm g hg

end
end FarmerJohnson.Sampling

#print axioms FarmerJohnson.Sampling.fstTuple_cons
#print axioms FarmerJohnson.Sampling.sndTuple_cons
#print axioms FarmerJohnson.Sampling.productMean_fst_marginal
#print axioms FarmerJohnson.Sampling.productMean_snd_marginal
#print axioms FarmerJohnson.Sampling.productMean_const
#print axioms FarmerJohnson.Sampling.productMean_add
#print axioms FarmerJohnson.Sampling.productMean_mul_left
#print axioms FarmerJohnson.Sampling.productMean_sum_coordinates
#print axioms FarmerJohnson.Sampling.productMean_average_coordinates
#print axioms FarmerJohnson.Sampling.expect_abs_sub_le_expect_abs
#print axioms FarmerJohnson.Sampling.productMean_coupling_le
#print axioms FarmerJohnson.Sampling.sampling_mean_contraction
