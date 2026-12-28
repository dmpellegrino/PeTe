import FarmerJohnson.SamplingVectorLift
import FarmerJohnson.GeneralSummingExactNorm

/-! The finite-fiber sampling lemma, with the genuine extended-real
Lipschitz summing constant and lower limit over positive sample sizes. -/
open scoped BigOperators ENNReal
open Filter Topology
namespace FarmerJohnson.Sampling

noncomputable section
variable {S W Z : Type*} [PseudoMetricSpace S] [PseudoMetricSpace W]
  [Fintype W] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- A bound along a frequent set of positive sample sizes suffices:
the scalar error vanishes and the exact lifted numerator is fixed. -/
theorem sampling_average_admissible_frequently
    (f : S → Z) (b : W → Z)
    (μ : S → W → ℝ) (hμ : ∀ x w, 0 ≤ μ x w) (hsum : ∀ x, ∑ w, μ x w = 1)
    (hfiber : ∀ x w, μ x w ≠ 0 → b w = f x)
    (B : ℝ) (hB : 0 ≤ B) (hdiam : ∀ w w' : W, dist w w' ≤ B)
    (hcouple : ∀ x y : S, ∃ γ : W × W → ℝ, (∀ z, 0 ≤ γ z) ∧
      (∀ w, ∑ w', γ (w,w') = μ x w) ∧ (∀ w', ∑ w, γ (w,w') = μ y w') ∧
      expect γ (fun ab => dist ab.1 ab.2) ≤ dist x y)
    (p K : ℝ) (hp : 1 ≤ p) (hK : 0 ≤ K)
    (h : ∃ᶠ n : ℕ in atTop, Summing.Admissible (averageMap (m := n+1) b) p K) :
    Summing.Admissible f p K := by
  intro k u v a ha
  change Real.rpow (Summing.poweredNumerator f u v a p) (1/p) ≤
    K*Summing.ordinaryDenominator u v a p
  let D := Summing.ordinaryDenominator u v a p
  let A := (∑ i, a i)^(1/p)
  have hz := (sampling_rate_tendsto_zero B p).comp (tendsto_add_atTop_nat 1)
  have hlim : Tendsto (fun n : ℕ => K*(D+2*(B*((n+1:ℕ):ℝ)^(-1/max 2 p))*A))
      atTop (𝓝 (K*D)) := by
    simpa only [Function.comp_apply, mul_zero, zero_mul, add_zero] using
      ((tendsto_const_nhds.add ((hz.const_mul 2).mul_const A)).const_mul K)
  apply ge_of_tendsto_of_frequently hlim
  refine h.mono ?_
  intro n hn
  exact sampling_finite_test_bound f (averageMap (m := n+1) b) μ hμ hsum
    (fun x z hz => averageMap_eq_on_support b (μ x) (f x) (hfiber x) z hz)
    B hB hdiam hcouple p K hp hK hn u v a ha

/-- The full Section 8 sampling lemma. The shifted natural sequence
ranges over every positive sample size. In particular the finite lower
limit case holds without assuming a uniform constant on all samples,
and the infinite lower limit is included in the statement. -/
theorem sampling_piLExtended_le_liminf
    (f : S → Z) (b : W → Z)
    (μ : S → W → ℝ) (hμ : ∀ x w, 0 ≤ μ x w) (hsum : ∀ x, ∑ w, μ x w = 1)
    (hfiber : ∀ x w, μ x w ≠ 0 → b w = f x)
    (B : ℝ) (hB : 0 ≤ B) (hdiam : ∀ w w' : W, dist w w' ≤ B)
    (hcouple : ∀ x y : S, ∃ γ : W × W → ℝ, (∀ z, 0 ≤ γ z) ∧
      (∀ w, ∑ w', γ (w,w') = μ x w) ∧ (∀ w', ∑ w, γ (w,w') = μ y w') ∧
      expect γ (fun ab => dist ab.1 ab.2) ≤ dist x y)
    (p : ℝ) (hp : 1 ≤ p) :
    Summing.piLExtended f p ≤
      liminf (fun n : ℕ => Summing.piLExtended (averageMap (m := n+1) b) p) atTop := by
  by_contra! h
  obtain ⟨C,hC,hCf⟩ := exists_between h
  have hCtop : C ≠ ⊤ := ne_of_lt (hCf.trans_le le_top)
  have hp0 : 0 < p := by linarith
  have hfq : ∃ᶠ n : ℕ in atTop,
      Summing.piLExtended (averageMap (m := n+1) b) p < C :=
    frequently_lt_of_liminf_lt (h := hC)
  have had : ∃ᶠ n : ℕ in atTop,
      Summing.Admissible (averageMap (m := n+1) b) p C.toReal := by
    refine hfq.mono ?_
    intro n hn
    apply (Summing.piLExtended_le_iff_admissible _ p C.toReal hp0 ENNReal.toReal_nonneg).mp
    rw [ENNReal.ofReal_toReal hCtop]
    exact hn.le
  have hF := sampling_average_admissible_frequently f b μ hμ hsum hfiber
    B hB hdiam hcouple p C.toReal hp ENNReal.toReal_nonneg had
  have hle := Summing.piLExtended_le_of_admissible f p C.toReal ENNReal.toReal_nonneg hF
  rw [ENNReal.ofReal_toReal hCtop] at hle
  exact (not_lt_of_ge hle) hCf

end
end FarmerJohnson.Sampling
#print axioms FarmerJohnson.Sampling.sampling_average_admissible_frequently
#print axioms FarmerJohnson.Sampling.sampling_piLExtended_le_liminf
