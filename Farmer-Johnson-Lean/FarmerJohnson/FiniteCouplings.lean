import FarmerJohnson.GeneralSumming

/-! Mean scalar contractions under a finite coupling. This implements
the coupling estimate for sampling on metric fibers and for the
edge-toggle matching in the finite ℓ₁ testing construction. -/

open scoped BigOperators
namespace FarmerJohnson.FiniteCouplings

variable {W S : Type*} [Fintype W] [PseudoMetricSpace W] [PseudoMetricSpace S]

/-- A finite distribution, parametrized by the source point. -/
def mean (μ : S → W → ℝ) (g : W → ℝ) (x : S) : ℝ :=
  ∑ a : W, μ x a * g a

/-- Two given finite distributions are coupled with a prescribed
expected transportation budget. The marginal equalities are exact. -/
def Coupling (u v : W → ℝ) (r : ℝ) (κ : W → W → ℝ) : Prop :=
  (∀ a b, 0 ≤ κ a b) ∧
  (∀ a, ∑ b : W, κ a b = u a) ∧
  (∀ b, ∑ a : W, κ a b = v b) ∧
  (∑ a : W, ∑ b : W, κ a b * dist a b) ≤ r

omit [PseudoMetricSpace W] in
theorem mean_difference_eq (u v g : W → ℝ) (κ : W → W → ℝ)
    (hrow : ∀ a, ∑ b : W, κ a b = u a)
    (hcol : ∀ b, ∑ a : W, κ a b = v b) :
    (∑ a : W, u a * g a) - (∑ b : W, v b * g b) =
      ∑ a : W, ∑ b : W, κ a b * (g a-g b) := by
  calc
    _ = (∑ a : W, ∑ b : W, κ a b * g a) -
        (∑ b : W, ∑ a : W, κ a b * g b) := by
      simp only [← Finset.sum_mul, hrow, hcol]
    _ = _ := by
      rw [Finset.sum_comm (f := fun b a : W => κ a b * g b)]
      simp only [← Finset.sum_sub_distrib, mul_sub]

theorem mean_abs_le_transport (u v g : W → ℝ) (κ : W → W → ℝ)
    (r : ℝ) (hc : Coupling u v r κ) (hg : LipschitzWith 1 g) :
    |(∑ a : W, u a * g a) - (∑ b : W, v b * g b)| ≤ r := by
  rw [mean_difference_eq u v g κ hc.2.1 hc.2.2.1]
  calc
    _ ≤ ∑ a : W, |∑ b : W, κ a b * (g a-g b)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a : W, ∑ b : W, |κ a b * (g a-g b)| :=
      Finset.sum_le_sum fun a _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a : W, ∑ b : W, κ a b * dist a b := by
      apply Finset.sum_le_sum
      intro a _
      apply Finset.sum_le_sum
      intro b _
      rw [abs_mul, abs_of_nonneg (hc.1 a b)]
      have h : |g a-g b| ≤ dist a b := by
        simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using hg.dist_le_mul a b
      exact mul_le_mul_of_nonneg_left h (hc.1 a b)
    _ ≤ r := hc.2.2.2

/-- A transport coupling for every pair of fibers turns any scalar
contraction on W into a scalar contraction on the labels S. -/
theorem mean_lipschitz (μ : S → W → ℝ)
    (hc : ∀ x y, ∃ κ : W → W → ℝ, Coupling (μ x) (μ y) (dist x y) κ)
    (g : W → ℝ) (hg : LipschitzWith 1 g) : LipschitzWith 1 (mean μ g) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  obtain ⟨κ,hκ⟩ := hc x y
  simpa only [Real.dist_eq, NNReal.coe_one, one_mul, mean] using
    mean_abs_le_transport (μ x) (μ y) g κ (dist x y) hκ hg

/-- Explicit deterministic matching coupling. -/
noncomputable def graphCoupling (u : W → ℝ) (e : W ≃ W) (a b : W) : ℝ := by
  classical
  exact if e a = b then u a else 0

/-- A measure-preserving bijection whose displacement is bounded by r
on the positive-mass support produces the required finite coupling. -/
theorem graphCoupling_valid (u v : W → ℝ) (e : W ≃ W)
    (hu : ∀ a, 0 ≤ u a) (hprob : ∑ a : W, u a = 1)
    (hpres : ∀ a, v (e a) = u a) (r : ℝ)
    (hdisp : ∀ a, 0 < u a → dist a (e a) ≤ r) :
    Coupling u v r (graphCoupling u e) := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b
    unfold graphCoupling
    split <;> simp_all
  · intro a
    simp [graphCoupling, eq_comm]
  · intro b
    have he (a : W) : e a = b ↔ a = e.symm b := by
      constructor
      · intro h
        simpa using congrArg e.symm h
      · intro h
        rw [h, e.apply_symm_apply]
    simp only [graphCoupling, he, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    exact (hpres (e.symm b)).symm.trans (by rw [e.apply_symm_apply])
  · calc
      _ = ∑ a : W, u a * dist a (e a) := by
        apply Finset.sum_congr rfl
        intro a _
        simp [graphCoupling, apply_ite, eq_comm]
      _ ≤ ∑ a : W, u a * r := by
        apply Finset.sum_le_sum
        intro a _
        by_cases hz : u a = 0
        · rw [hz, zero_mul, zero_mul]
        · exact mul_le_mul_of_nonneg_left (hdisp a (lt_of_le_of_ne (hu a) (Ne.symm hz))) (hu a)
      _ = r := by rw [← Finset.sum_mul, hprob, one_mul]

end FarmerJohnson.FiniteCouplings

#print axioms FarmerJohnson.FiniteCouplings.mean_difference_eq
#print axioms FarmerJohnson.FiniteCouplings.mean_abs_le_transport
#print axioms FarmerJohnson.FiniteCouplings.mean_lipschitz
#print axioms FarmerJohnson.FiniteCouplings.graphCoupling_valid
