import FarmerJohnson.SamplingLiminf

/-! Restrict lifted tests to their positive-mass support. This variant
allows the vector map to be defined on the union of fibers alone and
takes no vector-valued extension theorem for granted. -/
open scoped BigOperators
namespace FarmerJohnson.Sampling
noncomputable section

variable {I A Y : Type*} [Fintype I] [PseudoMetricSpace A] [PseudoMetricSpace Y]

/-- Any weighted test supported on a nonempty subset can be evaluated
there with exactly the same numerator and ordinary scalar supremum.
Zero-weight endpoints may be replaced by a fixed point of the subset. -/
theorem admissible_on_weight_support (s : Set A) (z : s) (T : A → Y) (p C : ℝ)
    (hT : Summing.Admissible (fun t : s => T t.val) p C)
    (u v : I → A) (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hu : ∀ i, w i ≠ 0 → u i ∈ s) (hv : ∀ i, w i ≠ 0 → v i ∈ s) :
    Real.rpow (Summing.poweredNumerator T u v w p) (1/p) ≤
      C*Summing.ordinaryDenominator u v w p := by
  classical
  let u' : I → s := fun i => if h : w i ≠ 0 then ⟨u i,hu i h⟩ else z
  let v' : I → s := fun i => if h : w i ≠ 0 then ⟨v i,hv i h⟩ else z
  have H := admissible_fintype (fun t : s => T t.val) p C hT u' v' w hw
  rw [Summing.ordinaryDenominator_subtype] at H
  have hN : Summing.poweredNumerator (fun t : s => T t.val) u' v' w p =
      Summing.poweredNumerator T u v w p := by
    unfold Summing.poweredNumerator
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : w i = 0 <;> simp [u',v',hi]
  have hD : Summing.ordinaryDenominator (fun i => (u' i).val) (fun i => (v' i).val) w p =
      Summing.ordinaryDenominator u v w p := by
    unfold Summing.ordinaryDenominator Summing.scalarValues
    congr 1
    apply congrArg Set.range
    funext g
    congr 1
    unfold Summing.poweredScalarSum
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : w i = 0 <;> simp [u',v',hi]
  rwa [hN,hD] at H

variable {W S : Type*} [Fintype W] [PseudoMetricSpace W] [PseudoMetricSpace S]

/-- Finite-m recovery from a summing constant on any subset containing
the support of every product measure. Arbitrary values of the ambient
vector map outside that subset have no influence on this proof. -/
theorem sampling_finite_support_bound {m : ℕ} [NeZero m]
    (s : Set (SampleTuple W m)) (z : s) (f : S → Y) (b : SampleTuple W m → Y)
    (μ : S → W → ℝ) (hμ : ∀ x w, 0 ≤ μ x w) (hsum : ∀ x, ∑ w, μ x w = 1)
    (hfiber : ∀ x (t : Fin m → W), tupleMass (μ x) t ≠ 0 →
      b (SampleTuple.mk t) = f x)
    (hsupp : ∀ x (t : Fin m → W), tupleMass (μ x) t ≠ 0 → SampleTuple.mk t ∈ s)
    (B : ℝ) (hB : 0 ≤ B) (hdiam : ∀ w w' : W, dist w w' ≤ B)
    (hcouple : ∀ x y : S, ∃ γ : W × W → ℝ, (∀ z, 0 ≤ γ z) ∧
      (∀ w, ∑ w', γ (w,w') = μ x w) ∧ (∀ w', ∑ w, γ (w,w') = μ y w') ∧
      expect γ (fun ab => dist ab.1 ab.2) ≤ dist x y)
    (p C : ℝ) (hp : 1 ≤ p) (hC : 0 ≤ C)
    (hb : Summing.Admissible (fun t : s => b t.val) p C)
    (u v : I → S) (a : I → ℝ) (ha : ∀ i, 0 ≤ a i) :
    Real.rpow (Summing.poweredNumerator f u v a p) (1/p) ≤
      C*(Summing.ordinaryDenominator u v a p+2*(B*(m:ℝ)^(-1/max 2 p))*(∑ i, a i)^(1/p)) := by
  let U : I × (Fin m → W) × (Fin m → W) → SampleTuple W m := fun l => SampleTuple.mk l.2.1
  let V : I × (Fin m → W) × (Fin m → W) → SampleTuple W m := fun l => SampleTuple.mk l.2.2
  let w : I × (Fin m → W) × (Fin m → W) → ℝ :=
    liftWeight a (fun i => tupleMass (μ (u i))) (fun i => tupleMass (μ (v i)))
  have hw : ∀ l, 0 ≤ w l := liftWeight_nonneg a _ _ ha
      (fun i => tupleMass_nonneg (μ (u i)) (hμ (u i)))
      (fun i => tupleMass_nonneg (μ (v i)) (hμ (v i)))
  have hu : ∀ l, w l ≠ 0 → U l ∈ s := by
    intro l hl
    apply hsupp (u l.1) l.2.1
    intro h
    exact hl (by simp [w,liftWeight,h])
  have hv : ∀ l, w l ≠ 0 → V l ∈ s := by
    intro l hl
    apply hsupp (v l.1) l.2.2
    intro h
    exact hl (by simp [w,liftWeight,h])
  have H := admissible_on_weight_support s z b p C hb U V w hw hu hv
  dsimp [U,V,w] at H
  rw [lifted_numerator_eq f b μ hsum hfiber u v a p] at H
  exact H.trans (mul_le_mul_of_nonneg_left
    (lifted_denominator_le u v a ha μ hμ hsum B hB hdiam hcouple p hp) hC)

end
end FarmerJohnson.Sampling
#print axioms FarmerJohnson.Sampling.admissible_on_weight_support
#print axioms FarmerJohnson.Sampling.sampling_finite_support_bound
