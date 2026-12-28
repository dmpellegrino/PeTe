import FarmerJohnson.SamplingCoupling
import FarmerJohnson.GeneralSummingProperties
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The complete scalar sampling comparison in the article's ordinary
weighted scalar denominator, and removal of the vanishing error. -/
open scoped BigOperators
open Filter Topology
namespace FarmerJohnson.Sampling
noncomputable section

variable {I W : Type*} [Fintype I] [Fintype W]

theorem iid_lifted_scalar_comparison {m : ℕ} (hm : 0 < m)
    (a : I → ℝ) (ha : ∀ i, 0 ≤ a i) (μ ν : I → W → ℝ)
    (hμ : ∀ i u, 0 ≤ μ i u) (hν : ∀ i u, 0 ≤ ν i u)
    (hμsum : ∀ i, ∑ u, μ i u = 1) (hνsum : ∀ i, ∑ u, ν i u = 1)
    (d : W → W → ℝ) (hself : ∀ u, d u u = 0) (B : ℝ) (hB : 0 ≤ B)
    (hdiam : ∀ u v, d u v ≤ B) (g : (Fin m → W) → ℝ)
    (hg : ∀ u v, |g u-g v| ≤ averagedDist d u v)
    (p D : ℝ) (hp : 1 ≤ p)
    (hmean : weightedLp a p (fun i => productMean (μ i) g-productMean (ν i) g) ≤ D) :
    weightedLp (liftWeight a (fun i => tupleMass (μ i)) (fun i => tupleMass (ν i))) p
      (fun l => g l.2.1-g l.2.2) ≤ D+2*(B*(m:ℝ)^(-1/max 2 p))*(∑ i, a i)^(1/p) := by
  let δ := B*(m:ℝ)^(-1/max 2 p)
  have hδ : 0 ≤ δ := mul_nonneg hB (Real.rpow_nonneg (by positivity) _)
  have hp0 : 0 < p := by linarith
  exact lifted_sampling_comparison a _ _ ha
    (fun i => tupleMass_nonneg (μ i) (hμ i))
    (fun i => tupleMass_nonneg (ν i) (hν i))
    (fun i => tupleMass_sum_one (μ i) (hμsum i) m)
    (fun i => tupleMass_sum_one (ν i) (hνsum i) m)
    p δ D hp hδ g (fun i => productMean (μ i) g) (fun i => productMean (ν i) g)
    hmean
    (fun i => averaged_metric_deviation_le hm (μ i) (hμ i) (hμsum i)
      d hself B hB hdiam g hg p hp0)
    (fun i => averaged_metric_deviation_le hm (ν i) (hν i) (hνsum i)
      d hself B hB hdiam g hg p hp0)

/-- With the metric coupling hypothesis, the mean part is bounded by
the actual scalar supremum on the label space, not an abstract D. -/
theorem sampling_comparison_ordinary {S : Type*} [PseudoMetricSpace S]
    {m : ℕ} (hm : 0 < m)
    (u v : I → S) (a : I → ℝ) (ha : ∀ i, 0 ≤ a i)
    (μ : S → W → ℝ) (hμ : ∀ x w, 0 ≤ μ x w) (hsum : ∀ x, ∑ w, μ x w = 1)
    (d : W → W → ℝ) (hself : ∀ w, d w w = 0)
    (B : ℝ) (hB : 0 ≤ B) (hdiam : ∀ w w', d w w' ≤ B)
    (hcouple : ∀ x y : S, ∃ γ : W × W → ℝ, (∀ z, 0 ≤ γ z) ∧
      (∀ w, ∑ w', γ (w,w') = μ x w) ∧ (∀ w', ∑ w, γ (w,w') = μ y w') ∧
      expect γ (fun ab => d ab.1 ab.2) ≤ dist x y)
    (g : (Fin m → W) → ℝ) (hg : ∀ u v, |g u-g v| ≤ averagedDist d u v)
    (p : ℝ) (hp : 1 ≤ p) :
    weightedLp (liftWeight a (fun i => tupleMass (μ (u i)))
      (fun i => tupleMass (μ (v i)))) p (fun l => g l.2.1-g l.2.2) ≤
      Summing.ordinaryDenominator u v a p+2*(B*(m:ℝ)^(-1/max 2 p))*(∑ i, a i)^(1/p) := by
  let G : S → ℝ := fun x => productMean (μ x) g
  have hG : LipschitzWith 1 G := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa only [Real.dist_eq, one_mul, NNReal.coe_one] using
      sampling_mean_contraction dist μ hsum d hcouple hm g hg x y
  have hp0 : 0 < p := by linarith
  have hBdd := Summing.scalarValues_bddAbove u v a ha p hp0.le
    (fun r => Real.rpow r (1/p)) (fun _ _ hx hxy => Real.rpow_le_rpow hx hxy (by positivity))
  have hmean : weightedLp a p (fun i => G (u i)-G (v i)) ≤
      Summing.ordinaryDenominator u v a p := by
    exact le_csSup hBdd ⟨⟨G,hG⟩,rfl⟩
  exact iid_lifted_scalar_comparison hm a ha (fun i => μ (u i)) (fun i => μ (v i))
    (fun i => hμ (u i)) (fun i => hμ (v i)) (fun i => hsum (u i)) (fun i => hsum (v i))
    d hself B hB hdiam g hg p _ hp hmean

/-- The manuscript's sampling error tends to zero at every fixed
exponent; no rates beyond the finite variance estimate are assumed. -/
theorem sampling_rate_tendsto_zero (B p : ℝ) :
    Tendsto (fun m : ℕ => B*(m:ℝ)^(-1/max 2 p)) atTop (𝓝 0) := by
  have hmax : (0:ℝ) < max 2 p := (by norm_num : (0:ℝ) < 2).trans_le (le_max_left _ _)
  have h := (tendsto_rpow_neg_atTop (one_div_pos.mpr hmax)).comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop)
  simpa only [Function.comp_apply, neg_div, mul_zero] using h.const_mul B

/-- The final uniform-K comparison as the sample size tends to infinity. -/
theorem sampling_error_remove (N K D B p A : ℝ)
    (h : ∀ m : ℕ, 0 < m → N ≤ K*(D+2*(B*(m:ℝ)^(-1/max 2 p))*A)) :
    N ≤ K*D := by
  have hz := sampling_rate_tendsto_zero B p
  have hlim : Tendsto (fun m : ℕ => K*(D+2*(B*(m:ℝ)^(-1/max 2 p))*A))
      atTop (𝓝 (K*D)) := by
    simpa only [mul_zero, zero_mul, add_zero] using
      ((tendsto_const_nhds.add ((hz.const_mul 2).mul_const A)).const_mul K)
  exact ge_of_tendsto hlim (eventually_atTop.2 ⟨1, fun m hm => h m (by omega)⟩)

end
end FarmerJohnson.Sampling

#print axioms FarmerJohnson.Sampling.iid_lifted_scalar_comparison
#print axioms FarmerJohnson.Sampling.sampling_comparison_ordinary
#print axioms FarmerJohnson.Sampling.sampling_rate_tendsto_zero
#print axioms FarmerJohnson.Sampling.sampling_error_remove
