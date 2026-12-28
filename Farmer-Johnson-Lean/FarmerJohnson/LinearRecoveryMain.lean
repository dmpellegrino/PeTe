import FarmerJohnson.BoxLatticeTransfer
import FarmerJohnson.ZZZZZBoxScalar
import FarmerJohnson.LinearRecoveryMainConditional

/-! Full recovery of the absolutely summing norm from ordinary Hamming
cube contractions, and exact attainment on real ℓ₁. This discharges
the final box hypothesis by the actual scalar integral estimate. -/
noncomputable section
open scoped BigOperators ENNReal
open MeasureTheory
namespace FarmerJohnson.LinearRecovery
open LatticeVector BoxLatticeTransfer BoxCells BoxGradient BoxScalar
open Summing OrdinaryMetricCube WeightedInterpolation

theorem global_scalar_box_bound (d L h : ℕ) (q : ℝ≥0∞) [Fact (1≤q)] [Nonempty (Fin d)]
    (p : ℝ) (hp : 1≤p) (hh : 0<h) (hL : h≤L)
    (hq : p.HolderConjugate q.toReal ∨ p=1 ∧ q=∞) :
    GlobalBoxScalarBound d L h q p
      ((h:ℝ)+2*(d:ℝ)^(1/q.toReal)*((d:ℝ)*(1-(h:ℝ)/L))^(1/p)) := by
  letI : MeasurableSpace (E d q) := borel _
  letI : BorelSpace (E d q) := ⟨rfl⟩
  let μ : Measure (E d q) := Measure.addHaar
  letI : Measure.IsAddHaarMeasure μ := by dsimp [μ]; infer_instance
  intro G hG
  have hgrad : ∀ x, ∑ i, |gradient q G x i|^p≤1 := by
    intro x
    rcases hq with hpq | ⟨hp1,hqtop⟩
    · exact gradient_powered_le q G hG p hpq x
    · subst p
      subst q
      simpa only [Real.rpow_one] using gradient_endpoint_le G hG x
  have H := scalar_box_bound d L h q μ G hG p hp hh hL hgrad
  have hround : roundingError d q=(d:ℝ)^(1/q.toReal) := by
    unfold roundingError
    split_ifs with hq
    · rw [hq,ENNReal.toReal_top,div_zero,Real.rpow_zero]
    · rfl
  rw [hround] at H
  exact H

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The box implication is now a theorem: no remaining analytic
hypothesis or assumed box inequality. -/
theorem squareBoxEstimatesFromOrdinary_proved (U : X →L[ℝ] Y) (p : ℝ) (hp : 1≤p) :
    SquareBoxEstimatesFromOrdinary U p := by
  intro K hK hOrd q inst hq d x h hh
  have hp0 : 0<p := lt_of_lt_of_le zero_lt_one hp
  by_cases hd : d=0
  · subst d
    have hN : linearNumerator U x p=0 := by
      unfold linearNumerator
      rw [Finset.sum_of_isEmpty]
      exact Real.zero_rpow (by positivity : 1/p ≠ 0)
    rw [hN,mul_zero]
    have hR : 0 ≤ (h:ℝ)+2*(0:ℝ)^(1/q.toReal)*((0:ℝ)*squareBoxLambda h)^(1/p) := by
      rw [zero_mul]
      exact add_nonneg (Nat.cast_nonneg _) (mul_nonneg
        (mul_nonneg (by norm_num) (Real.rpow_nonneg (by norm_num) _))
        (Real.rpow_nonneg (by norm_num) _))
    simpa only [Nat.cast_zero] using mul_nonneg (mul_nonneg hK (norm_nonneg (synthesis q x))) hR
  · letI : Nonempty (Fin d) := ⟨⟨0,Nat.pos_of_ne_zero hd⟩⟩
    have hh0 : 0<h := by omega
    have hL : h≤h^2 := by nlinarith
    have hs := global_scalar_box_bound d (h^2) h q p hp hh0 hL hq
    have hn := lattice_box_numerical d (h^2) h q U x p K _ hp hK hh0 hL hOrd hs
    simpa only [squareBoxLambda] using hn

/-- The absolutely summing norm is the supremum of ordinary finite
Hamming-cube tests, including the value ∞. -/
theorem linearPiExtended_eq_cubeTestSup (U : X →L[ℝ] Y) (p : ℝ) (hp : 1≤p) :
    linearPiExtended U p = cubeTestSup U p :=
  linearPiExtended_eq_cubeTestSup_of_box U p hp (squareBoxEstimatesFromOrdinary_proved U p hp)

/-- Linear and Lipschitz summing agree in this exact extended norm. -/
theorem piLExtended_eq_linearPiExtended (U : X →L[ℝ] Y) (p : ℝ) (hp : 1≤p) :
    piLExtended U p = linearPiExtended U p :=
  (piLExtended_eq_cubeTestSup_of_box U p hp (squareBoxEstimatesFromOrdinary_proved U p hp)).trans
    (linearPiExtended_eq_cubeTestSup U p hp).symm

variable [CompleteSpace X]

/-- The supremum is attained on actual real ℓ₁ by a contraction, even
for a linear operator that is not absolutely p-summing. -/
theorem exists_realL1_attaining_linearPi (U : X →L[ℝ] Y) (p : ℝ) (hp : 1≤p) :
    ∃ F : RealL1 → X, LipschitzWith 1 F ∧ piLExtended (U ∘ F) p=linearPiExtended U p :=
  exists_realL1_attaining_linearPi_of_box U p hp (squareBoxEstimatesFromOrdinary_proved U p hp)

/-- Exact maximum formulation of the theorem over all ℓ₁ contractions. -/
theorem isGreatest_realL1_test_value (U : X →L[ℝ] Y) (p : ℝ) (hp : 1≤p) :
    IsGreatest (Set.range (fun F : {F : RealL1 → X // LipschitzWith 1 F} =>
      piLExtended (U ∘ F.val) p)) (linearPiExtended U p) := by
  obtain ⟨F,hF,hval⟩ := exists_realL1_attaining_linearPi U p hp
  refine ⟨⟨⟨F,hF⟩,hval⟩,?_⟩
  rintro _ ⟨G,rfl⟩
  exact (piLExtended_precompose U G.val G.property p (lt_of_lt_of_le zero_lt_one hp)).trans
    (le_of_eq (piLExtended_eq_linearPiExtended U p hp))

/-- The manuscript's two equalities and actual attainment in a single
extended-real statement. -/
theorem linear_recovery_full (U : X →L[ℝ] Y) (p : ℝ) (hp : 1≤p) :
    linearPiExtended U p = cubeTestSup U p ∧
      IsGreatest (Set.range (fun F : {F : RealL1 → X // LipschitzWith 1 F} =>
        piLExtended (U ∘ F.val) p)) (linearPiExtended U p) :=
  ⟨linearPiExtended_eq_cubeTestSup U p hp,isGreatest_realL1_test_value U p hp⟩

end FarmerJohnson.LinearRecovery
end

#print axioms FarmerJohnson.LinearRecovery.global_scalar_box_bound
#print axioms FarmerJohnson.LinearRecovery.squareBoxEstimatesFromOrdinary_proved
#print axioms FarmerJohnson.LinearRecovery.linearPiExtended_eq_cubeTestSup
#print axioms FarmerJohnson.LinearRecovery.piLExtended_eq_linearPiExtended
#print axioms FarmerJohnson.LinearRecovery.exists_realL1_attaining_linearPi
#print axioms FarmerJohnson.LinearRecovery.isGreatest_realL1_test_value
#print axioms FarmerJohnson.LinearRecovery.linear_recovery_full
