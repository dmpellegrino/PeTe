import FarmerJohnson.ParitySeparation
import Mathlib.Analysis.Normed.Lp.PiLp

/-! Actual finite-dimensional ℓ₁ realization, uniform parity-fiber
matching, and the scalar mean contraction of the ℓ₁ testing theorem. -/

open scoped BigOperators
namespace FarmerJohnson.ParityFibers
variable {V : Type*} [Fintype V] [LinearOrder V]

section Pseudo
variable [PseudoMetricSpace V]

/-- The coordinate vector records the weight of precisely each present edge. -/
noncomputable def l1Embedding (u : Cube V) : PiLp 1 (fun _ : Edge V => ℝ) :=
  (WithLp.equiv 1 _).symm (fun e : Edge V => if u e = 1 then edgeWeight e else 0)

theorem l1Embedding_dist (u v : Cube V) :
    dist (l1Embedding u) (l1Embedding v) = weightedDist u v := by
  rw [PiLp.dist_eq_of_L1]
  unfold weightedDist
  apply Finset.sum_congr rfl
  intro e _
  change dist (if u e = 1 then edgeWeight e else 0)
    (if v e = 1 then edgeWeight e else 0) =
      if u e=v e then 0 else edgeWeight e
  have hw : 0 ≤ edgeWeight e := dist_nonneg
  rcases bit_cases (u e) with hu|hu <;> rcases bit_cases (v e) with hv|hv <;>
    simp [hu,hv,Real.dist_eq,abs_of_nonneg hw,abs_neg]

omit [PseudoMetricSpace V] in
/-- Exact preservation of uniform finite means under the edge matching. -/
theorem uniform_mean_match (o x y : V) (hne : x ≠ y) (g : Fiber o y → ℝ) :
    ((Fintype.card (Fiber o x):ℝ)⁻¹) * ∑ u : Fiber o x, g (fiberMatch o x y hne u) =
      ((Fintype.card (Fiber o y):ℝ)⁻¹) * ∑ v : Fiber o y, g v := by
  rw [fiber_card_eq o x y, (fiberMatch o x y hne).sum_comp g]

omit [PseudoMetricSpace V] in
theorem uniform_probability_normalized (o x : V) :
    (∑ _ : Fiber o x, ((Fintype.card (Fiber o x):ℝ)⁻¹)) = 1 := by
  have hc : (Fintype.card (Fiber o x):ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (fiber_card_pos o x))
  simp [hc]

/-- The mean scalar function on the labels is a contraction, because
the matching is uniform-measure-preserving at exactly d(x,y). -/
noncomputable def meanOnFibers (o : V) (g : Cube V → ℝ) (x : V) : ℝ :=
  ((Fintype.card (Fiber o x):ℝ)⁻¹) * ∑ u : Fiber o x, g u.val

theorem meanOnFibers_lipschitz (o : V) (g : Cube V → ℝ)
    (hg : ∀ u v, |g u-g v| ≤ weightedDist u v) :
    LipschitzWith 1 (meanOnFibers o g) := by
  classical
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq,NNReal.coe_one,one_mul]
  by_cases hxy : x=y
  · subst y
    simp
  · have hc : (Fintype.card (Fiber o x):ℝ) ≠ 0 := by
      exact_mod_cast Nat.ne_of_gt (fiber_card_pos o x)
    have hn : 0 ≤ ((Fintype.card (Fiber o x):ℝ)⁻¹) := by positivity
    unfold meanOnFibers
    rw [← uniform_mean_match o x y hxy (fun v => g v.val),
      ← mul_sub,abs_mul,abs_of_nonneg hn,← Finset.sum_sub_distrib]
    calc
      _ ≤ ((Fintype.card (Fiber o x):ℝ)⁻¹) *
          ∑ u : Fiber o x, |g u.val - g (fiberMatch o x y hxy u).val| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hn
      _ ≤ ((Fintype.card (Fiber o x):ℝ)⁻¹) * ∑ _ : Fiber o x, dist x y := by
        apply mul_le_mul_of_nonneg_left _ hn
        apply Finset.sum_le_sum
        intro u _
        exact (hg _ _).trans_eq (fiberMatch_displacement o x y hxy u)
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        rw [← mul_assoc,inv_mul_cancel₀ hc,one_mul]

/-- In particular scalar contractions on the actual ℓ₁ realization
have contracting uniform means on the fibers. -/
theorem meanOfL1Contraction (o : V) (g : PiLp 1 (fun _ : Edge V => ℝ) → ℝ)
    (hg : LipschitzWith 1 g) :
    LipschitzWith 1 (meanOnFibers o (g ∘ l1Embedding)) := by
  apply meanOnFibers_lipschitz
  intro u v
  rw [← l1Embedding_dist]
  simpa only [Function.comp_apply, Real.dist_eq, NNReal.coe_one, one_mul] using
    hg.dist_le_mul (l1Embedding u) (l1Embedding v)

end Pseudo

section Metric
variable [MetricSpace V]

omit [Fintype V] in
/-- The parity cube is genuinely a finite metric subspace of ℓ₁
when the original space is a metric space. -/
theorem l1Embedding_injective :
    Function.Injective (l1Embedding (V := V)) := by
  intro u v h
  funext e
  have he : (l1Embedding u) e = (l1Embedding v) e := congrArg (fun z => z e) h
  change (if u e = 1 then edgeWeight e else 0) =
    (if v e = 1 then edgeWeight e else 0) at he
  have hw : edgeWeight e ≠ 0 := by
    exact dist_ne_zero.mpr (ne_of_lt e.property)
  rcases bit_cases (u e) with hu|hu <;> rcases bit_cases (v e) with hv|hv <;>
    simp_all [hw]

end Metric

end FarmerJohnson.ParityFibers

#print axioms FarmerJohnson.ParityFibers.l1Embedding_dist
#print axioms FarmerJohnson.ParityFibers.l1Embedding_injective
#print axioms FarmerJohnson.ParityFibers.uniform_mean_match
#print axioms FarmerJohnson.ParityFibers.uniform_probability_normalized
#print axioms FarmerJohnson.ParityFibers.meanOnFibers_lipschitz
#print axioms FarmerJohnson.ParityFibers.meanOfL1Contraction
