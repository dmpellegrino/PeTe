import FarmerJohnson.ScalarInfExtension
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

open MeasureTheory
open scoped ENNReal NNReal
namespace FarmerJohnson.IntegralExtension
noncomputable section
variable {Ω X I : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [PseudoMetricSpace X]

theorem ae_norm_le_norm (f : Lp ℝ ∞ μ) : ∀ᵐ ω ∂μ, ‖f ω‖ ≤ ‖f‖ := by
  have h := ae_le_eLpNormEssSup (f := (f : Ω → ℝ)) (μ := μ)
  rw [← eLpNorm_exponent_top, ← Lp.enorm_def] at h
  filter_upwards [h] with ω hω
  exact NNReal.coe_le_coe.mpr (ENNReal.coe_le_coe.mp (by simpa only [enorm_eq_nnnorm] using hω))

theorem ae_norm_diff_le (f g : Lp ℝ ∞ μ) :
    ∀ᵐ ω ∂μ, |f ω-g ω| ≤ ‖f-g‖ := by
  filter_upwards [ae_norm_le_norm (f-g), Lp.coeFn_sub f g] with ω h he
  change (f-g) ω = f ω - g ω at he
  rw [he] at h
  simpa [Real.norm_eq_abs] using h

variable [Countable I] [Nonempty I]

theorem countable_LInf_extension [IsFiniteMeasure μ]
    (x : I → X) (A : I → Lp ℝ ∞ μ) (K : NNReal)
    (hA : ∀ i j, dist (A i) (A j) ≤ (K:ℝ)*dist (x i) (x j)) :
    ∃ G : X → Lp ℝ ∞ μ, LipschitzWith K G ∧ ∀ i, G (x i) = A i := by
  have hAE : ∀ᵐ ω ∂μ, ∀ i j, |A i ω-A j ω| ≤ (K:ℝ)*dist (x i) (x j) := by
    refine ae_all_iff.2 (fun i => ae_all_iff.2 (fun j => ?_))
    filter_upwards [ae_norm_diff_le (A i) (A j)] with ω h
    exact h.trans (by simpa only [dist_eq_norm] using hA i j)
  let g (z : X) (ω : Ω) : ℝ := mcInf x (fun i => A i ω) (K:ℝ) z
  have hgmeas (z : X) : AEMeasurable (g z) μ := by
    apply AEMeasurable.iInf
    intro i
    exact (Lp.aestronglyMeasurable (A i)).aemeasurable.add aemeasurable_const
  have hmem (z : X) : MemLp (g z) ∞ μ := by
    let i0 : I := Classical.choice inferInstance
    apply memLp_top_of_bound (hgmeas z).aestronglyMeasurable (‖A i0‖ + (K:ℝ)*dist z (x i0))
    filter_upwards [hAE, ae_norm_le_norm (A i0)] with ω hω h0
    have h1 := mcInf_anchor x (fun i => A i ω) K K.coe_nonneg hω i0 z
    change |g z ω - A i0 ω| ≤ _ at h1
    rw [Real.norm_eq_abs] at h0 ⊢
    calc
      |g z ω| = |(g z ω - A i0 ω) + A i0 ω| := by ring_nf
      _ ≤ |g z ω - A i0 ω| + |A i0 ω| := abs_add_le _ _
      _ ≤ _ := by linarith [add_le_add h1 h0]
  let G (z : X) : Lp ℝ ∞ μ := (hmem z).toLp (g z)
  refine ⟨G, LipschitzWith.of_dist_le_mul (fun z w => ?_), fun i => ?_⟩
  · rw [dist_eq_norm]
    have hb : ∀ᵐ ω ∂μ, ‖(G z-G w) ω‖ ≤ (K:ℝ)*dist z w := by
      filter_upwards [Lp.coeFn_sub (G z) (G w), (hmem z).coeFn_toLp, (hmem w).coeFn_toLp, hAE] with ω hs hz hw hω
      change (G z-G w) ω = G z ω-G w ω at hs
      change G z ω = g z ω at hz
      change G w ω = g w ω at hw
      rw [hs, hz, hw, Real.norm_eq_abs]
      exact mcInf_lipschitz_diff x (fun i => A i ω) K K.coe_nonneg hω z w
    have hh := Lp.norm_le_of_ae_bound (mul_nonneg K.coe_nonneg dist_nonneg) hb
    simpa using hh
  · apply Lp.ext
    filter_upwards [(hmem (x i)).coeFn_toLp, hAE] with ω hω h
    change G (x i) ω = g (x i) ω at hω
    rw [hω]
    exact mcInf_extends x (fun i => A i ω) K K.coe_nonneg h i


/-- A countably indexed Lipschitz factorization through a real L∞ space extends. -/
theorem countable_factorization_extends [IsFiniteMeasure μ]
    {Y : Type*} [PseudoMetricSpace Y]
    (x : I → X) (A : I → Lp ℝ ∞ μ) (K L : NNReal)
    (B : Lp ℝ ∞ μ → Y) (T : I → Y)
    (hA : ∀ i j, dist (A i) (A j) ≤ (K:ℝ)*dist (x i) (x j))
    (hB : LipschitzWith L B) (hT : ∀ i, B (A i) = T i) :
    ∃ F : X → Y, LipschitzWith (L*K) F ∧ ∀ i, F (x i) = T i := by
  obtain ⟨G,hG,hx⟩ := countable_LInf_extension x A K hA
  exact ⟨B ∘ G, hB.comp hG, fun i => by simpa only [Function.comp_apply,hx] using hT i⟩

end
end FarmerJohnson.IntegralExtension

#print axioms FarmerJohnson.IntegralExtension.ae_norm_le_norm
#print axioms FarmerJohnson.IntegralExtension.ae_norm_diff_le
#print axioms FarmerJohnson.IntegralExtension.countable_LInf_extension

#print axioms FarmerJohnson.IntegralExtension.countable_factorization_extends
