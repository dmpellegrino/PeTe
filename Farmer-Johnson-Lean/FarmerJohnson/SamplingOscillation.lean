import FarmerJohnson.SamplingVariance
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Convex.Jensen

/-! Averaged sum metrics give the coordinate bound and the uniform
scalar oscillation bound. Jensen and the diameter bound give the
manuscript's Lp estimate B m^{-1/max(2,p)} for every p>0. -/

open scoped BigOperators
namespace FarmerJohnson.Sampling
noncomputable section

variable {W : Type*}

def averagedDist {m : ℕ} (d : W → W → ℝ) (u v : Fin m → W) : ℝ :=
  (∑ i, d (u i) (v i))/(m:ℝ)

theorem averagedDist_coordinate_le {m : ℕ} (hm : 0 < m)
    (d : W → W → ℝ) (hself : ∀ x, d x x = 0) (B : ℝ)
    (hdiam : ∀ x y, d x y ≤ B)
    (i : Fin m) (u v : Fin m → W) (huv : ∀ j, j ≠ i → u j = v j) :
    averagedDist d u v ≤ B/(m:ℝ) := by
  unfold averagedDist
  rw [Finset.sum_eq_single i]
  · exact div_le_div_of_nonneg_right (hdiam _ _) (by positivity)
  · intro j _ hj
    rw [huv j hj, hself]
  · intro h
    exact (h (Finset.mem_univ _)).elim

theorem averagedDist_le_diameter {m : ℕ} (hm : 0 < m)
    (d : W → W → ℝ) (B : ℝ) (hdiam : ∀ x y, d x y ≤ B)
    (u v : Fin m → W) : averagedDist d u v ≤ B := by
  have hmR : 0 < (m:ℝ) := by exact_mod_cast hm
  apply (div_le_iff₀ hmR).2
  calc
    ∑ i, d (u i) (v i) ≤ ∑ _i : Fin m, B := Finset.sum_le_sum fun i _ => hdiam _ _
    _ = B*(m:ℝ) := by simp [mul_comm]

theorem coordBound_of_averaged {m : ℕ} (hm : 0 < m)
    (d : W → W → ℝ) (hself : ∀ x, d x x = 0) (B : ℝ)
    (hdiam : ∀ x y, d x y ≤ B) (g : (Fin m → W) → ℝ)
    (hg : ∀ u v, |g u-g v| ≤ averagedDist d u v) :
    CoordBound g (B/(m:ℝ)) := by
  intro i u v huv
  exact (hg _ _).trans (averagedDist_coordinate_le hm d hself B hdiam i u v huv)

variable [Fintype W]

theorem averaged_metric_variance_le {m : ℕ} (hm : 0 < m)
    (μ : W → ℝ) (hμ : ∀ a, 0 ≤ μ a) (hsum : ∑ a, μ a = 1)
    (d : W → W → ℝ) (hself : ∀ x, d x x = 0)
    (B : ℝ) (hB : 0 ≤ B) (hdiam : ∀ x y, d x y ≤ B)
    (g : (Fin m → W) → ℝ) (hg : ∀ u v, |g u-g v| ≤ averagedDist d u v) :
    productVariance μ g ≤ B^2/(m:ℝ) :=
  averaged_variance_le μ hμ hsum hm g B hB (coordBound_of_averaged hm d hself B hdiam g hg)

theorem averaged_metric_mean_oscillation {m : ℕ} (hm : 0 < m)
    (μ : W → ℝ) (hμ : ∀ a, 0 ≤ μ a) (hsum : ∑ a, μ a = 1)
    (d : W → W → ℝ) (B : ℝ) (hdiam : ∀ x y, d x y ≤ B)
    (g : (Fin m → W) → ℝ) (hg : ∀ u v, |g u-g v| ≤ averagedDist d u v)
    (u : Fin m → W) : |g u-productMean μ g| ≤ B :=
  abs_sub_mean_le _ g (tupleMass_nonneg μ hμ) (tupleMass_sum_one μ hsum m) B
    (fun u v => (hg u v).trans (averagedDist_le_diameter hm d B hdiam u v)) u

def productMoment (μ : W → ℝ) {m : ℕ} (g : (Fin m → W) → ℝ) (p : ℝ) : ℝ :=
  productMean μ (fun u => |g u-productMean μ g|^p)

def productDeviation (μ : W → ℝ) {m : ℕ} (g : (Fin m → W) → ℝ) (p : ℝ) : ℝ :=
  (productMoment μ g p)^(1/p)

theorem productMoment_nonneg (μ : W → ℝ) (hμ : ∀ a, 0 ≤ μ a)
    {m : ℕ} (g : (Fin m → W) → ℝ) (p : ℝ) : 0 ≤ productMoment μ g p :=
  Finset.sum_nonneg fun u _ => mul_nonneg (tupleMass_nonneg μ hμ u)
    (Real.rpow_nonneg (abs_nonneg _) _)

theorem productVariance_nonneg (μ : W → ℝ) (hμ : ∀ a, 0 ≤ μ a)
    {m : ℕ} (g : (Fin m → W) → ℝ) : 0 ≤ productVariance μ g :=
  Finset.sum_nonneg fun u _ => mul_nonneg (tupleMass_nonneg μ hμ u) (sq_nonneg _)

/-- The moment comparison at exponents at most two is Jensen applied
to the nonnegative square and the finite normalized product weights. -/
theorem productMoment_le_variance_rpow (μ : W → ℝ) (hμ : ∀ a, 0 ≤ μ a)
    (hsum : ∑ a, μ a = 1) {m : ℕ} (g : (Fin m → W) → ℝ)
    (p : ℝ) (hp : 0 < p) (hp2 : p ≤ 2) :
    productMoment μ g p ≤ (productVariance μ g)^(p/2) := by
  have hJ := (Real.concaveOn_rpow (show 0 ≤ p/2 by positivity) (show p/2 ≤ 1 by linarith)).le_map_sum
    (t := Finset.univ) (w := tupleMass μ)
    (p := fun u : Fin m → W => (g u-productMean μ g)^2)
    (fun u _ => tupleMass_nonneg μ hμ u) (tupleMass_sum_one μ hsum m)
    (fun u _ => Set.mem_Ici.mpr (sq_nonneg (g u-productMean μ g)))
  have hpw (z : ℝ) : (z^2)^(p/2) = |z|^p := by
    rw [← sq_abs, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]
    congr 1
    ring
  simp only [smul_eq_mul, hpw] at hJ
  exact hJ

/-- At exponents at least two, the uniform bound on each centered
increment directly controls its higher moment. -/
theorem productMoment_le_diameter_pow (μ : W → ℝ) (hμ : ∀ a, 0 ≤ μ a)
    {m : ℕ} (g : (Fin m → W) → ℝ) (p B : ℝ) (hp : 2 ≤ p)
    (h : ∀ u, |g u-productMean μ g| ≤ B) :
    productMoment μ g p ≤ B^(p-2)*productVariance μ g := by
  unfold productMoment productMean productVariance variance
  rw [← expect_mul_left]
  apply expect_mono _ _ _ (tupleMass_nonneg μ hμ)
  intro u
  let z := g u-expect (tupleMass μ) g
  have hz : |z| ≤ B := h u
  calc
    |z|^p = |z|^(p-2+(2:ℝ)) := by congr 1; ring
    _ = |z|^(p-2)*|z|^(2:ℝ) := Real.rpow_add_of_nonneg (abs_nonneg _) (by linarith) (by norm_num)
    _ ≤ B^(p-2)*|z|^(2:ℝ) := mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (abs_nonneg _) hz (by linarith)) (Real.rpow_nonneg (abs_nonneg _) _)
    _ = B^(p-2)*z^2 := by rw [Real.rpow_two, sq_abs]

private theorem root_of_div_pow (B M r : ℝ) (hB : 0 ≤ B) (hM : 0 ≤ M) (hr : 0 < r) :
    (B^r/M)^(1/r) = B*M^(-1/r) := by
  rw [Real.div_rpow (Real.rpow_nonneg hB _) hM, ← Real.rpow_mul hB]
  rw [show r*(1/r)=1 by field_simp [hr.ne'], Real.rpow_one]
  rw [show -1/r = -(1/r) by ring, Real.rpow_neg hM, div_eq_mul_inv]

/-- Exact scalar deviation rate for the parity-fiber sampling proof.
It holds for arbitrary finite iid laws and every p>0. -/
theorem averaged_metric_deviation_le {m : ℕ} (hm : 0 < m)
    (μ : W → ℝ) (hμ : ∀ a, 0 ≤ μ a) (hsum : ∑ a, μ a = 1)
    (d : W → W → ℝ) (hself : ∀ x, d x x = 0)
    (B : ℝ) (hB : 0 ≤ B) (hdiam : ∀ x y, d x y ≤ B)
    (g : (Fin m → W) → ℝ) (hg : ∀ u v, |g u-g v| ≤ averagedDist d u v)
    (p : ℝ) (hp : 0 < p) :
    productDeviation μ g p ≤ B*(m:ℝ)^(-1/max 2 p) := by
  have hvar := averaged_metric_variance_le hm μ hμ hsum d hself B hB hdiam g hg
  have hv0 := productVariance_nonneg μ hμ g
  have hm0 : 0 ≤ (m:ℝ) := by positivity
  have hpInv : 0 < 1/p := by positivity
  unfold productDeviation
  by_cases h : p ≤ 2
  · rw [max_eq_left h]
    have H := Real.rpow_le_rpow (productMoment_nonneg μ hμ g p)
      (productMoment_le_variance_rpow μ hμ hsum g p hp h) hpInv.le
    rw [← Real.rpow_mul hv0, show (p/2)*(1/p)=(1/2:ℝ) by field_simp [hp.ne']; ring] at H
    refine H.trans ?_
    calc
      _ ≤ (B^2/(m:ℝ))^(1/2:ℝ) := Real.rpow_le_rpow hv0 hvar (by norm_num)
      _ = B*(m:ℝ)^(-1/(2:ℝ)) := by
        rw [← Real.rpow_two]
        exact root_of_div_pow B m 2 hB hm0 (by norm_num)
  · have hp2 : 2 ≤ p := le_of_lt (lt_of_not_ge h)
    rw [max_eq_right hp2]
    have hpM := productMoment_le_diameter_pow μ hμ g p B hp2
      (averaged_metric_mean_oscillation hm μ hμ hsum d B hdiam g hg)
    have hpM' : productMoment μ g p ≤ B^p/(m:ℝ) := calc
      _ ≤ B^(p-2)*productVariance μ g := hpM
      _ ≤ B^(p-2)*(B^2/(m:ℝ)) := mul_le_mul_of_nonneg_left hvar (Real.rpow_nonneg hB _)
      _ = _ := by
        rw [← mul_div_assoc, ← Real.rpow_two,
          ← Real.rpow_add_of_nonneg hB (show 0 ≤ p-2 by linarith) (by norm_num : 0 ≤ (2:ℝ))]
        congr 2
        ring
    exact (Real.rpow_le_rpow (productMoment_nonneg μ hμ g p) hpM' hpInv.le).trans_eq
      (root_of_div_pow B m p hB hm0 hp)

end
end FarmerJohnson.Sampling

#print axioms FarmerJohnson.Sampling.averagedDist_coordinate_le
#print axioms FarmerJohnson.Sampling.averagedDist_le_diameter
#print axioms FarmerJohnson.Sampling.coordBound_of_averaged
#print axioms FarmerJohnson.Sampling.averaged_metric_variance_le
#print axioms FarmerJohnson.Sampling.averaged_metric_mean_oscillation
#print axioms FarmerJohnson.Sampling.productMoment_nonneg
#print axioms FarmerJohnson.Sampling.productVariance_nonneg
#print axioms FarmerJohnson.Sampling.productMoment_le_variance_rpow
#print axioms FarmerJohnson.Sampling.productMoment_le_diameter_pow
#print axioms FarmerJohnson.Sampling.averaged_metric_deviation_le
