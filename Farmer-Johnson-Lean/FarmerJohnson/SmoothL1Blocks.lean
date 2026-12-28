import FarmerJohnson.SmoothTestPreservation
import FarmerJohnson.LinearRecoveryMain

/-! Smooth, compact-range, finite-dimensional-domain contractions have
summing quotients arbitrarily close to the entire absolutely summing norm.
In the nonsumming case this yields blocks with arbitrarily large violations. -/
noncomputable section
open scoped BigOperators ENNReal NNReal ContDiff
open Set
namespace FarmerJohnson.Mollification
open Summing OrdinaryMetricCube WeightedInterpolation LinearRecovery

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem exists_smooth_L1Block_of_lt_linearPi (U : X →L[ℝ] Y)
    (p C : ℝ) (hp : 1 ≤ p) (hC : 0 ≤ C)
    (hlt : ENNReal.ofReal C < linearPiExtended U p) :
    ∃ n : ℕ, ∃ f : PiLp 1 (fun _ : Fin n => ℝ) → X,
      ContDiff ℝ ∞ f ∧ LipschitzWith 1 f ∧
      (∃ S : Set X, S.Finite ∧ ∀ x, f x ∈ convexHull ℝ S) ∧
      IsCompact (closure (range f)) ∧ ENNReal.ofReal C < piLExtended (U ∘ f) p := by
  have hp' : 0 < p := lt_of_lt_of_le zero_lt_one hp
  rw [linearPiExtended_eq_cubeTestSup U p hp] at hlt
  change ENNReal.ofReal C < ⨆ q, cubeTestValue U p q at hlt
  obtain ⟨q,hq⟩ := lt_iSup_iff.mp hlt
  rcases q with ⟨n,A⟩
  change ENNReal.ofReal C < piLExtended (U ∘ A.val) p at hq
  have hq' := hq.trans_le (cube_norm_le_pointedExtension U.toLinearMap p hp' A.val)
  have hbad : ¬ Admissible (U ∘ pointedExtension A.val) p C := by
    intro h
    exact (not_lt_of_ge ((piLExtended_le_iff_admissible _ p C hp' hC).mpr h)) hq'
  let S := range (pointedAssignment A.val)
  have hS : S.Finite := finite_range _
  have hmem : ∀ x, pointedExtension A.val x ∈ convexHull ℝ S := by
    intro x
    exact globalExtension_mem_convexHull n (pointedAssignment A.val) (fun i => x i)
  obtain ⟨f,hfd,hfL,hfS,hfc,hfnot⟩ :=
    exists_smooth_finite_hull_failure (pointedExtension A.val)
      (pointedExtension_lipschitz A.val A.property) S hS hmem U U.continuous p C hp' hbad
  refine ⟨n,f,hfd,hfL,⟨S,hS,hfS⟩,hfc,?_⟩
  exact lt_of_not_ge (fun h => hfnot ((piLExtended_le_iff_admissible _ p C hp' hC).mp h))

theorem exists_smooth_L1Block_top (U : X →L[ℝ] Y) (p C : ℝ)
    (hp : 1 ≤ p) (hC : 0 ≤ C) (htop : linearPiExtended U p = ⊤) :
    ∃ n : ℕ, ∃ f : PiLp 1 (fun _ : Fin n => ℝ) → X,
      ContDiff ℝ ∞ f ∧ LipschitzWith 1 f ∧
      (∃ S : Set X, S.Finite ∧ ∀ x, f x ∈ convexHull ℝ S) ∧
      IsCompact (closure (range f)) ∧ ENNReal.ofReal C < piLExtended (U ∘ f) p :=
  exists_smooth_L1Block_of_lt_linearPi U p C hp hC (by rw [htop]; exact ENNReal.ofReal_lt_top)

end FarmerJohnson.Mollification

#print axioms FarmerJohnson.Mollification.exists_smooth_L1Block_of_lt_linearPi
#print axioms FarmerJohnson.Mollification.exists_smooth_L1Block_top
