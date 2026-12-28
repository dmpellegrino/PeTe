import FarmerJohnson.SamplingMetric

/-! The vector numerator is unchanged under the independent sampling
lift. Together with the ordinary scalar comparison, this proves
recovery of the weighted summing inequality from a uniform bound on
all sample averages. -/
open scoped BigOperators
namespace FarmerJohnson.Sampling
noncomputable section

variable {I W S Y : Type*} [Fintype I] [Fintype W]
variable [PseudoMetricSpace S] [PseudoMetricSpace Y]

/-- The general summing test can be indexed by any finite type, not
only a Fin list. This is exact reindexing of its true scalar supremum. -/
theorem admissible_fintype (T : S → Y) (p C : ℝ)
    (hT : Summing.Admissible T p C) (u v : I → S) (w : I → ℝ)
    (hw : ∀ i, 0 ≤ w i) :
    Real.rpow (Summing.poweredNumerator T u v w p) (1/p) ≤
      C*Summing.ordinaryDenominator u v w p := by
  let e := (Fintype.equivFin I).symm
  have H := hT (Fintype.card I) (u ∘ e) (v ∘ e) (w ∘ e) (fun i => hw (e i))
  have hN : Summing.poweredNumerator T (u ∘ e) (v ∘ e) (w ∘ e) p =
      Summing.poweredNumerator T u v w p :=
    e.sum_comp (fun i => w i*Real.rpow (dist (T (u i)) (T (v i))) p)
  have hD : Summing.ordinaryDenominator (u ∘ e) (v ∘ e) (w ∘ e) p =
      Summing.ordinaryDenominator u v w p := by
    unfold Summing.ordinaryDenominator
    congr 1
    ext r
    constructor
    · rintro ⟨g,rfl⟩
      refine ⟨g,?_⟩
      apply congrArg (fun z : ℝ => Real.rpow z (1/p))
      exact (e.sum_comp (fun i => w i*Real.rpow |g.val (u i)-g.val (v i)| p)).symm
    · rintro ⟨g,rfl⟩
      refine ⟨g,?_⟩
      apply congrArg (fun z : ℝ => Real.rpow z (1/p))
      exact e.sum_comp (fun i => w i*Real.rpow |g.val (u i)-g.val (v i)| p)
  change Real.rpow (Summing.poweredNumerator T (u ∘ e) (v ∘ e) (w ∘ e) p) (1/p)
    ≤ C*Summing.ordinaryDenominator (u ∘ e) (v ∘ e) (w ∘ e) p at H
  rwa [hN,hD] at H

variable [PseudoMetricSpace W]

omit [PseudoMetricSpace S] [PseudoMetricSpace W] in
/-- Exact numerator identity: only terms of positive sampling mass
matter, and every such sample has the prescribed vector value. -/
theorem lifted_numerator_eq {m : ℕ}
    (f : S → Y) (b : SampleTuple W m → Y)
    (μ : S → W → ℝ) (hsum : ∀ x, ∑ w, μ x w = 1)
    (hfiber : ∀ x (z : Fin m → W), tupleMass (μ x) z ≠ 0 → b (SampleTuple.mk z) = f x)
    (u v : I → S) (a : I → ℝ) (p : ℝ) :
    Summing.poweredNumerator b
      (fun l : I × (Fin m → W) × (Fin m → W) => SampleTuple.mk l.2.1)
      (fun l => SampleTuple.mk l.2.2)
      (liftWeight a (fun i => tupleMass (μ (u i))) (fun i => tupleMass (μ (v i)))) p =
      Summing.poweredNumerator f u v a p := by
  unfold Summing.poweredNumerator
  calc
    _ = expect (liftWeight a (fun i => tupleMass (μ (u i)))
        (fun i => tupleMass (μ (v i)))) (fun l => Real.rpow (dist (f (u l.1)) (f (v l.1))) p) := by
      unfold expect
      apply Finset.sum_congr rfl
      intro l _
      by_cases hl : tupleMass (μ (u l.1)) l.2.1 = 0
      · simp [liftWeight, hl]
      by_cases hr : tupleMass (μ (v l.1)) l.2.2 = 0
      · simp [liftWeight, hr]
      rw [hfiber _ _ hl, hfiber _ _ hr]
    _ = _ := lift_expect_constant a _ _
      (fun i => tupleMass_sum_one (μ (u i)) (hsum (u i)) m)
      (fun i => tupleMass_sum_one (μ (v i)) (hsum (v i)) m)
      (fun i => Real.rpow (dist (f (u i)) (f (v i))) p)

/-- The actual ordinary scalar supremum on the sample metric obeys
the scalar comparison uniformly over all its Lipschitz tests. -/
theorem lifted_denominator_le {m : ℕ} [NeZero m]
    (u v : I → S) (a : I → ℝ) (ha : ∀ i, 0 ≤ a i)
    (μ : S → W → ℝ) (hμ : ∀ x w, 0 ≤ μ x w) (hsum : ∀ x, ∑ w, μ x w = 1)
    (B : ℝ) (hB : 0 ≤ B) (hdiam : ∀ w w' : W, dist w w' ≤ B)
    (hcouple : ∀ x y : S, ∃ γ : W × W → ℝ, (∀ z, 0 ≤ γ z) ∧
      (∀ w, ∑ w', γ (w,w') = μ x w) ∧ (∀ w', ∑ w, γ (w,w') = μ y w') ∧
      expect γ (fun ab => dist ab.1 ab.2) ≤ dist x y)
    (p : ℝ) (hp : 1 ≤ p) :
    Summing.ordinaryDenominator
      (fun l : I × (Fin m → W) × (Fin m → W) => SampleTuple.mk l.2.1)
      (fun l => SampleTuple.mk l.2.2)
      (liftWeight a (fun i => tupleMass (μ (u i))) (fun i => tupleMass (μ (v i)))) p ≤
      Summing.ordinaryDenominator u v a p+2*(B*(m:ℝ)^(-1/max 2 p))*(∑ i, a i)^(1/p) := by
  let U : I × (Fin m → W) × (Fin m → W) → SampleTuple W m := fun l => SampleTuple.mk l.2.1
  let V : I × (Fin m → W) × (Fin m → W) → SampleTuple W m := fun l => SampleTuple.mk l.2.2
  let w : I × (Fin m → W) × (Fin m → W) → ℝ := liftWeight a (fun i => tupleMass (μ (u i))) (fun i => tupleMass (μ (v i)))
  change sSup (Summing.scalarValues U V w p (fun r => Real.rpow r (1/p))) ≤ _
  apply csSup_le (Summing.scalarValues_nonempty U V w p _)
  intro r hr
  rcases hr with ⟨g,rfl⟩
  let g' : (Fin m → W) → ℝ := fun z => g.val (SampleTuple.mk z)
  have hg' := sampleTuple_scalar_contraction g.val g.property
  change weightedLp w p (fun l => g' l.2.1-g' l.2.2) ≤ _
  exact sampling_comparison_ordinary (Nat.pos_of_ne_zero (NeZero.ne m))
    u v a ha μ hμ hsum dist dist_self B hB hdiam hcouple g' hg' p hp

/-- The finite-m comparison for an actual vector map on the sample
metric space, given the exact support values. -/
theorem sampling_finite_test_bound {m : ℕ} [NeZero m]
    (f : S → Y) (b : SampleTuple W m → Y)
    (μ : S → W → ℝ) (hμ : ∀ x w, 0 ≤ μ x w) (hsum : ∀ x, ∑ w, μ x w = 1)
    (hfiber : ∀ x (z : Fin m → W), tupleMass (μ x) z ≠ 0 → b (SampleTuple.mk z) = f x)
    (B : ℝ) (hB : 0 ≤ B) (hdiam : ∀ w w' : W, dist w w' ≤ B)
    (hcouple : ∀ x y : S, ∃ γ : W × W → ℝ, (∀ z, 0 ≤ γ z) ∧
      (∀ w, ∑ w', γ (w,w') = μ x w) ∧ (∀ w', ∑ w, γ (w,w') = μ y w') ∧
      expect γ (fun ab => dist ab.1 ab.2) ≤ dist x y)
    (p C : ℝ) (hp : 1 ≤ p) (hC : 0 ≤ C) (hb : Summing.Admissible b p C)
    (u v : I → S) (a : I → ℝ) (ha : ∀ i, 0 ≤ a i) :
    Real.rpow (Summing.poweredNumerator f u v a p) (1/p) ≤
      C*(Summing.ordinaryDenominator u v a p+2*(B*(m:ℝ)^(-1/max 2 p))*(∑ i, a i)^(1/p)) := by
  have H := admissible_fintype b p C hb
    (fun l : I × (Fin m → W) × (Fin m → W) => SampleTuple.mk l.2.1)
    (fun l => SampleTuple.mk l.2.2)
    (liftWeight a (fun i => tupleMass (μ (u i))) (fun i => tupleMass (μ (v i))))
    (liftWeight_nonneg a _ _ ha
      (fun i => tupleMass_nonneg (μ (u i)) (hμ (u i)))
      (fun i => tupleMass_nonneg (μ (v i)) (hμ (v i))))
  rw [lifted_numerator_eq f b μ hsum hfiber u v a p] at H
  exact H.trans (mul_le_mul_of_nonneg_left
    (lifted_denominator_le u v a ha μ hμ hsum B hB hdiam hcouple p hp) hC)

/-- Uniform bound for all sampled averages implies the original
summing inequality. This is exactly the limiting argument used in
parity-fiber recovery, with genuine supremum and vector numerator. -/
theorem sampling_average_admissible {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (f : S → Z) (b : W → Z)
    (μ : S → W → ℝ) (hμ : ∀ x w, 0 ≤ μ x w) (hsum : ∀ x, ∑ w, μ x w = 1)
    (hfiber : ∀ x w, μ x w ≠ 0 → b w = f x)
    (B : ℝ) (hB : 0 ≤ B) (hdiam : ∀ w w' : W, dist w w' ≤ B)
    (hcouple : ∀ x y : S, ∃ γ : W × W → ℝ, (∀ z, 0 ≤ γ z) ∧
      (∀ w, ∑ w', γ (w,w') = μ x w) ∧ (∀ w', ∑ w, γ (w,w') = μ y w') ∧
      expect γ (fun ab => dist ab.1 ab.2) ≤ dist x y)
    (p K : ℝ) (hp : 1 ≤ p) (hK : 0 ≤ K)
    (h : ∀ (m : ℕ) [NeZero m], Summing.Admissible (averageMap (m := m) b) p K) :
    Summing.Admissible f p K := by
  intro k u v a ha
  change Real.rpow (Summing.poweredNumerator f u v a p) (1/p) ≤
    K*Summing.ordinaryDenominator u v a p
  apply sampling_error_remove _ K _ B p ((∑ i, a i)^(1/p))
  intro m hm
  letI : NeZero m := ⟨Nat.ne_of_gt hm⟩
  exact sampling_finite_test_bound f (averageMap b) μ hμ hsum
    (fun x z hz => averageMap_eq_on_support b (μ x) (f x) (hfiber x) z hz)
    B hB hdiam hcouple p K hp hK (h m) u v a ha

end
end FarmerJohnson.Sampling

#print axioms FarmerJohnson.Sampling.admissible_fintype
#print axioms FarmerJohnson.Sampling.lifted_numerator_eq
#print axioms FarmerJohnson.Sampling.lifted_denominator_le
#print axioms FarmerJohnson.Sampling.sampling_finite_test_bound
#print axioms FarmerJohnson.Sampling.sampling_average_admissible
