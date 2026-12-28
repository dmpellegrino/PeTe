import FarmerJohnson.OrdinaryCubeL1Attainment
import FarmerJohnson.BoxLimitRecovery
import FarmerJohnson.OrdinaryCubeLinearComp

/-! Assembly of the linear recovery theorem, with the lattice scalar
box estimate singled out as its hypothesis. All remaining steps,
including the extended norm equalities and ℓ₁ attainment, are exact. -/
noncomputable section
open scoped ENNReal
namespace FarmerJohnson.LinearRecovery
open Summing OrdinaryMetricCube WeightedInterpolation

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Extended absolutely summing norm (∞ when no finite bound exists). -/
def linearPiExtended (U : X →L[ℝ] Y) (p : ℝ) : ENNReal :=
  sInf (Set.range (fun C : {C : ℝ // 0≤C ∧ LinearAdmissible U p C} => ENNReal.ofReal C.val))

theorem linearPiExtended_le_of_admissible (U : X →L[ℝ] Y) (p C : ℝ)
    (hC : 0 ≤ C) (hU : LinearAdmissible U p C) :
    linearPiExtended U p ≤ ENNReal.ofReal C :=
  sInf_le ⟨⟨C,hC,hU⟩,rfl⟩

theorem piLExtended_le_linearPiExtended (U : X →L[ℝ] Y) (p : ℝ) (hp : 0 < p) :
    piLExtended U p ≤ linearPiExtended U p := by
  apply le_sInf
  rintro _ ⟨C,rfl⟩
  exact piLExtended_le_of_linear U p C.val hp C.property.1 C.property.2
    (fun x : X => x) LipschitzWith.id

theorem cubeTestSup_le_linearPiExtended (U : X →L[ℝ] Y) (p : ℝ) (hp : 0 < p) :
    cubeTestSup U p ≤ linearPiExtended U p :=
  (cubeTestSup_le_piLExtended U p hp).trans (piLExtended_le_linearPiExtended U p hp)

/-- Remaining analytical implication: the ordinary cube tests imply the
lattice box estimates at the conjugate exponents. -/
def SquareBoxEstimatesFromOrdinary (U : X →L[ℝ] Y) (p : ℝ) : Prop :=
  ∀ C : ℝ, 0 ≤ C → (∀ k : ℕ, OrdinaryCubePoweredBound (Fin k) U.toLinearMap p (C^p)) →
    ∀ (q : ℝ≥0∞) [Fact (1≤q)], (p.HolderConjugate q.toReal ∨ p=1 ∧ q=∞) →
      SquareBoxEstimate U p C q

/-- Assuming only the lattice box implication, the extended absolutely
summing norm equals the ordinary cubical supremum, including ∞. -/
theorem linearPiExtended_eq_cubeTestSup_of_box (U : X →L[ℝ] Y) (p : ℝ) (hp : 1≤p)
    (hbox : SquareBoxEstimatesFromOrdinary U p) :
    linearPiExtended U p = cubeTestSup U p := by
  have hp0 : 0<p := lt_of_lt_of_le zero_lt_one hp
  apply le_antisymm _ (cubeTestSup_le_linearPiExtended U p hp0)
  by_cases htop : cubeTestSup U p=⊤
  · rw [htop]; exact le_top
  · let C := (cubeTestSup U p).toReal
    have hc : 0≤C := ENNReal.toReal_nonneg
    have heC : ENNReal.ofReal C=cubeTestSup U p := ENNReal.ofReal_toReal htop
    have hOrd : ∀ k : ℕ, OrdinaryCubePoweredBound (Fin k) U.toLinearMap p (C^p) :=
      fun k => ordinaryCubePoweredBound_of_cubeTestSup_le U.toLinearMap p C hp0 hc
        (by rw [heC]; exact le_rfl) k
    have hlin : LinearAdmissible U p C :=
      linearAdmissible_of_squareBox_estimates U p C hp (hbox C hc hOrd)
    rw [← heC]
    exact linearPiExtended_le_of_admissible U p C hc hlin

theorem piLExtended_eq_cubeTestSup_of_box (U : X →L[ℝ] Y) (p : ℝ) (hp : 1≤p)
    (hbox : SquareBoxEstimatesFromOrdinary U p) :
    piLExtended U p=cubeTestSup U p := by
  have hp0 : 0<p := lt_of_lt_of_le zero_lt_one hp
  apply le_antisymm _ (cubeTestSup_le_piLExtended U p hp0)
  exact (piLExtended_le_linearPiExtended U p hp0).trans (le_of_eq (linearPiExtended_eq_cubeTestSup_of_box U p hp hbox))

variable [CompleteSpace X]

/-- Conditional assembly of the final theorem: one genuine contraction
on real ℓ₁ attains the common extended linear and cubical norm. -/
theorem exists_realL1_attaining_linearPi_of_box (U : X →L[ℝ] Y) (p : ℝ) (hp : 1≤p)
    (hbox : SquareBoxEstimatesFromOrdinary U p) :
    ∃ F : RealL1 → X, LipschitzWith 1 F ∧
      piLExtended (U ∘ F) p=linearPiExtended U p := by
  have hp0 : 0<p := lt_of_lt_of_le zero_lt_one hp
  have hπ := piLExtended_eq_cubeTestSup_of_box U p hp hbox
  obtain ⟨F,hF,h⟩ := exists_realL1_attaining U.toLinearMap p hp0 hπ.symm
  exact ⟨F,hF,h.trans (hπ.trans (linearPiExtended_eq_cubeTestSup_of_box U p hp hbox).symm)⟩

end FarmerJohnson.LinearRecovery
end

#print axioms FarmerJohnson.LinearRecovery.linearPiExtended_le_of_admissible
#print axioms FarmerJohnson.LinearRecovery.piLExtended_le_linearPiExtended
#print axioms FarmerJohnson.LinearRecovery.cubeTestSup_le_linearPiExtended
#print axioms FarmerJohnson.LinearRecovery.linearPiExtended_eq_cubeTestSup_of_box
#print axioms FarmerJohnson.LinearRecovery.piLExtended_eq_cubeTestSup_of_box
#print axioms FarmerJohnson.LinearRecovery.exists_realL1_attaining_linearPi_of_box
