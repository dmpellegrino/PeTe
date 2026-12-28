import FarmerJohnson.ConvexMollification
import FarmerJohnson.OrdinaryCubeL1Attainment

/-! Strict violations of finite Lipschitz-summing tests survive sufficiently
small uniform perturbations. Mollification therefore preserves arbitrarily
large violations, retaining finite convex-hull range. -/
noncomputable section
open scoped BigOperators ENNReal NNReal ContDiff
open Set Metric
namespace FarmerJohnson.Mollification
open Summing

variable {G V Y : Type*} [PseudoMetricSpace G] [PseudoMetricSpace V] [PseudoMetricSpace Y]

theorem exists_uniform_radius_preserving_failure (g : G → V) (T : V → Y) (hT : Continuous T)
    (p C : ℝ) (hp : 0 < p) (hbad : ¬ Admissible (T ∘ g) p C) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ f : G → V, (∀ x, dist (f x) (g x) ≤ ε) →
      ¬ Admissible (T ∘ f) p C := by
  classical
  unfold Admissible TestAdmissible at hbad
  push_neg at hbad
  obtain ⟨k, u, v, w, hw, hbad⟩ := hbad
  let D := ordinaryDenominator u v w p
  let M : (Fin k → V) × (Fin k → V) → ℝ :=
    fun z => Real.rpow (∑ i, w i * Real.rpow (dist (T (z.1 i)) (T (z.2 i))) p) (1/p)
  have hM : Continuous M := by
    apply Continuous.rpow_const _ (fun _ => Or.inr (by positivity))
    apply continuous_finset_sum
    intro i hi
    apply continuous_const.mul
    apply Continuous.rpow_const _ (fun _ => Or.inr hp.le)
    exact (hT.comp ((continuous_apply i).comp continuous_fst)).dist
      (hT.comp ((continuous_apply i).comp continuous_snd))
  let z : (Fin k → V) × (Fin k → V) := (g ∘ u, g ∘ v)
  have hz : z ∈ {z' | C * D < M z'} := hbad
  have ho : IsOpen {z' | C * D < M z'} := isOpen_lt continuous_const hM
  obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp ho z hz
  refine ⟨r/2, by linarith, fun f hf hgood => ?_⟩
  let z' : (Fin k → V) × (Fin k → V) := (f ∘ u, f ∘ v)
  have hd : dist z' z ≤ r/2 := by
    rw [Prod.dist_eq]
    apply max_le
    · exact (dist_pi_le_iff (by linarith)).2 (fun i => hf (u i))
    · exact (dist_pi_le_iff (by linarith)).2 (fun i => hf (v i))
  have hlt : C * D < M z' := hball (show z' ∈ ball z r from mem_ball.mpr (by linarith))
  exact (not_lt_of_ge (hgood k u v w hw)) hlt

end FarmerJohnson.Mollification

namespace FarmerJohnson.Mollification
open Summing OrdinaryMetricCube WeightedInterpolation

variable {G V Y : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] [PseudoMetricSpace Y]

theorem exists_smooth_finite_hull_failure (g : G → V) (hg : LipschitzWith 1 g)
    (S : Set V) (hS : S.Finite) (hmem : ∀ x, g x ∈ convexHull ℝ S)
    (T : V → Y) (hT : Continuous T) (p C : ℝ) (hp : 0 < p)
    (hbad : ¬ Admissible (T ∘ g) p C) :
    ∃ f : G → V, ContDiff ℝ ∞ f ∧ LipschitzWith 1 f ∧
      (∀ x, f x ∈ convexHull ℝ S) ∧ IsCompact (closure (range f)) ∧
      ¬ Admissible (T ∘ f) p C := by
  obtain ⟨ε,hε,hkeep⟩ := exists_uniform_radius_preserving_failure g T hT p C hp hbad
  obtain ⟨f,hfd,hfL,hfε,hfS,hfc⟩ :=
    exists_finite_hull_smooth_approximation g 1 hg S hS hmem ε hε
  exact ⟨f,hfd,hfL,hfS,hfc,hkeep f hfε⟩

end FarmerJohnson.Mollification

#print axioms FarmerJohnson.Mollification.exists_uniform_radius_preserving_failure
#print axioms FarmerJohnson.Mollification.exists_smooth_finite_hull_failure
