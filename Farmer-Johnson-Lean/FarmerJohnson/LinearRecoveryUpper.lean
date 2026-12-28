import FarmerJohnson.GeneralSummingProperties
import Mathlib.Analysis.NormedSpace.OperatorNorm.Basic

/-! The upper direction in recovery of absolutely summing norms:
precomposition of a linear p-summing map with any metric contraction
does not increase its ordinary Lipschitz p-summing constant. -/
open scoped BigOperators
namespace FarmerJohnson.LinearRecovery
open Summing

variable {A X Y : Type*} [PseudoMetricSpace A]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]

noncomputable def linearNumerator {k : ℕ} (U : X →L[ℝ] Y) (x : Fin k → X) (p : ℝ) : ℝ :=
  Real.rpow (∑ i, Real.rpow ‖U (x i)‖ p) (1/p)

def weakValues {k : ℕ} (x : Fin k → X) (p : ℝ) : Set ℝ :=
  Set.range fun L : {L : X →L[ℝ] ℝ // ‖L‖ ≤ 1} =>
    Real.rpow (∑ i, Real.rpow |L.val (x i)| p) (1/p)

noncomputable def weakNorm {k : ℕ} (x : Fin k → X) (p : ℝ) : ℝ :=
  sSup (weakValues x p)

def LinearAdmissible (U : X →L[ℝ] Y) (p C : ℝ) : Prop :=
  ∀ (k : ℕ) (x : Fin k → X), linearNumerator U x p ≤ C * weakNorm x p

theorem functional_comp_contraction (F : A → X) (hF : LipschitzWith 1 F)
    (L : X →L[ℝ] ℝ) (hL : ‖L‖ ≤ 1) : LipschitzWith 1 (fun x => L (F x)) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq, ← map_sub, ← Real.norm_eq_abs, NNReal.coe_one, one_mul]
  calc
    ‖L (F x-F y)‖ ≤ ‖L‖ * ‖F x-F y‖ := L.le_opNorm _
    _ ≤ ‖F x-F y‖ := mul_le_of_le_one_left (norm_nonneg _) hL
    _ ≤ dist x y := by
      simpa only [dist_eq_norm, NNReal.coe_one, one_mul] using hF.dist_le_mul x y

theorem weighted_norm_rpow (U : X →L[ℝ] Y) (x y : X) (a p : ℝ)
    (ha : 0 ≤ a) (hp : 0 < p) :
    Real.rpow ‖U ((Real.rpow a (1/p)) • (x-y))‖ p =
      a * Real.rpow (dist (U x) (U y)) p := by
  have ha' : 0 ≤ Real.rpow a (1/p) := Real.rpow_nonneg ha _
  rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg ha']
  change (a^(1/p:ℝ) * ‖U (x-y)‖)^p = a * (dist (U x) (U y))^p
  rw [Real.mul_rpow (Real.rpow_nonneg ha _) (norm_nonneg _), ← Real.rpow_mul ha,
    show (1/p:ℝ)*p = 1 by field_simp [hp.ne'], Real.rpow_one,
    map_sub, ← dist_eq_norm]

theorem admissible_of_linear (U : X →L[ℝ] Y) (p C : ℝ) (hp : 0 < p)
    (hC : 0 ≤ C) (hU : LinearAdmissible U p C)
    (F : A → X) (hF : LipschitzWith 1 F) : Admissible (fun x => U (F x)) p C := by
  intro k u v w hw
  let x : Fin k → X := fun i => (Real.rpow (w i) (1/p)) • (F (u i)-F (v i))
  have hnum : linearNumerator U x p =
      Real.rpow (poweredNumerator (fun z => U (F z)) u v w p) (1/p) := by
    unfold linearNumerator poweredNumerator x
    simp only [weighted_norm_rpow U _ _ _ _ (hw _) hp]
  have hweak : weakNorm x p ≤ ordinaryDenominator u v w p := by
    unfold weakNorm
    apply csSup_le
    · exact ⟨_, ⟨⟨0,by simp⟩,rfl⟩⟩
    · rintro _ ⟨L,rfl⟩
      let g : A → ℝ := fun z => L.val (F z)
      have hg : LipschitzWith 1 g := functional_comp_contraction F hF L.val L.property
      have heq : Real.rpow (∑ i : Fin k, Real.rpow |L.val (x i)| p) (1/p) =
          Real.rpow (poweredScalarSum u v w p g) (1/p) := by
        unfold poweredScalarSum x
        apply congrArg (fun r : ℝ => Real.rpow r (1/p))
        apply Finset.sum_congr rfl
        intro i _
        rw [← Real.norm_eq_abs, weighted_norm_rpow L.val _ _ _ _ (hw i) hp, Real.dist_eq]
      change Real.rpow (∑ i : Fin k, Real.rpow |L.val (x i)| p) (1/p) ≤
        ordinaryDenominator u v w p
      rw [heq]
      exact le_csSup
        (scalarValues_bddAbove u v w hw p hp.le _ (fun _ _ ha hab =>
          Real.rpow_le_rpow ha hab (by positivity))) ⟨⟨g,hg⟩,rfl⟩
  change Real.rpow (poweredNumerator (fun z => U (F z)) u v w p) (1/p) ≤
    C * ordinaryDenominator u v w p
  rw [← hnum]
  exact (hU k x).trans (mul_le_mul_of_nonneg_left hweak hC)

theorem piLExtended_le_of_linear (U : X →L[ℝ] Y) (p C : ℝ) (hp : 0 < p)
    (hC : 0 ≤ C) (hU : LinearAdmissible U p C)
    (F : A → X) (hF : LipschitzWith 1 F) :
    piLExtended (fun x => U (F x)) p ≤ ENNReal.ofReal C :=
  piLExtended_le_of_admissible _ p C hC (admissible_of_linear U p C hp hC hU F hF)

end FarmerJohnson.LinearRecovery

#print axioms FarmerJohnson.LinearRecovery.functional_comp_contraction
#print axioms FarmerJohnson.LinearRecovery.weighted_norm_rpow
#print axioms FarmerJohnson.LinearRecovery.admissible_of_linear
#print axioms FarmerJohnson.LinearRecovery.piLExtended_le_of_linear
