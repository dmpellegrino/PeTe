import FarmerJohnson.ZZK33Exact

/-! The ordinary scalar denominator is the genuine supremum of the p-th
roots, not merely a formal root of a supremum. -/
open scoped BigOperators
namespace FarmerJohnson.K33

noncomputable def rootedScalarValues (w : Fin 6 → Fin 6 → ℝ) (p : ℝ) : Set ℝ :=
  Set.range (fun g : {g : Fin 6 → ℝ // ScalarContraction g} =>
    Real.rpow (scalarSum w p g.val) (1/p))

noncomputable def ordinaryScalarDenominator (w : Fin 6 → Fin 6 → ℝ) (p : ℝ) : ℝ :=
  sSup (rootedScalarValues w p)

/-- The root of a powered supremum equals the supremum of rooted sums. -/
theorem ordinaryScalarDenominator_eq (w : Fin 6 → Fin 6 → ℝ)
    (hw : ∀ i j, 0 ≤ w i j) (p : ℝ) (hp : 0 < p) :
    ordinaryScalarDenominator w p = Real.rpow (denominator w p) (1/p) := by
  have hpInv : 0 < 1/p := by positivity
  have hNe : (rootedScalarValues w p).Nonempty :=
    ⟨_, ⟨⟨fun _ => 0, zero_contraction⟩, rfl⟩⟩
  have hBound : ∀ x ∈ rootedScalarValues w p, x ≤ Real.rpow (denominator w p) (1/p) := by
    rintro _ ⟨g, rfl⟩
    exact Real.rpow_le_rpow (scalarSum_nonneg w hw p g.val)
      (denominator_ge_scalar w hw p hp g.val g.property) hpInv.le
  have hBdd : BddAbove (rootedScalarValues w p) := ⟨_, hBound⟩
  have hUpper : ordinaryScalarDenominator w p ≤ Real.rpow (denominator w p) (1/p) :=
    csSup_le hNe hBound
  have h0 : 0 ≤ ordinaryScalarDenominator w p := by
    let g : {g : Fin 6 → ℝ // ScalarContraction g} := ⟨fun _ => 0, zero_contraction⟩
    have hgMem : Real.rpow (scalarSum w p g.val) (1/p) ∈ rootedScalarValues w p := ⟨g,rfl⟩
    exact (Real.rpow_nonneg (scalarSum_nonneg w hw p g.val) _).trans (le_csSup hBdd hgMem)
  have hinv : (1/p : ℝ)*p = 1 := by field_simp [ne_of_gt hp]
  have hpInv' : p*(1/p : ℝ) = 1 := by field_simp [ne_of_gt hp]
  have hFloor : denominator w p ≤ Real.rpow (ordinaryScalarDenominator w p) p := by
    apply denominator_le
    intro g hg
    have hgMem : Real.rpow (scalarSum w p g) (1/p) ∈ rootedScalarValues w p :=
      ⟨⟨g,hg⟩,rfl⟩
    have h := le_csSup hBdd hgMem
    have hs := Real.rpow_le_rpow (Real.rpow_nonneg (scalarSum_nonneg w hw p g) _) h hp.le
    change ((scalarSum w p g)^(1/p))^p ≤ (ordinaryScalarDenominator w p)^p at hs
    rw [← Real.rpow_mul (scalarSum_nonneg w hw p g), hinv, Real.rpow_one] at hs
    exact hs
  have hFinal := Real.rpow_le_rpow (denominator_nonneg w hw p hp) hFloor hpInv.le
  change (denominator w p)^(1/p) ≤ ((ordinaryScalarDenominator w p)^p)^(1/p) at hFinal
  rw [← Real.rpow_mul h0, hpInv', Real.rpow_one] at hFinal
  exact le_antisymm hUpper hFinal

/-- Genuine ordinary denominator for a finite list. -/
noncomputable def listOrdinaryDenominator {ι : Type*} [Fintype ι] (u v : ι → Fin 6)
    (weights : ι → ℝ) (p : ℝ) : ℝ :=
  sSup (Set.range (fun g : {g : Fin 6 → ℝ // ScalarContraction g} =>
    Real.rpow (listScalarSum u v weights p g.val) (1/p)))

theorem listOrdinaryDenominator_eq {ι : Type*} [Fintype ι] (u v : ι → Fin 6)
    (weights : ι → ℝ) (hw : ∀ i, 0 ≤ weights i) (p : ℝ) (hp : 0 < p) :
    listOrdinaryDenominator u v weights p = Real.rpow (listDenominator u v weights p) (1/p) := by
  have H := ordinaryScalarDenominator_eq (matrixWeights u v weights)
    (matrixWeights_nonneg u v weights hw) p hp
  rw [matrixWeights_denominator] at H
  simpa only [ordinaryScalarDenominator, rootedScalarValues, matrixWeights_scalarSum,
    listOrdinaryDenominator] using H

/-- Original finite-list inequality with rooted scalar sums inside their supremum. -/
def OriginalAdmissible (p C : ℝ) : Prop :=
  ∀ (k : ℕ) (u v : Fin k → Fin 6) (weights : Fin k → ℝ),
    (∀ l, 0 ≤ weights l) →
      Real.rpow (listNumerator u v weights p) (1/p) ≤
        C * listOrdinaryDenominator u v weights p

theorem originalAdmissible_iff (p C : ℝ) (hp : 0 < p) :
    OriginalAdmissible p C ↔ ListAdmissible p C := by
  constructor <;> intro h k u v weights hw
  · simpa only [listOrdinaryDenominator_eq u v weights hw p hp] using h k u v weights hw
  · rw [listOrdinaryDenominator_eq u v weights hw p hp]
    exact h k u v weights hw

/-- Exact ordinary constant of the original finite weighted test. -/
theorem original_isLeast (p : ℝ) (hp : 1 ≤ p) :
    IsLeast {C : ℝ | OriginalAdmissible p C} (Real.rpow 3 (1/p)) := by
  have hp0 : 0 < p := by linarith
  have H := ordinaryList_isLeast p hp
  refine ⟨(originalAdmissible_iff p _ hp0).2 H.1, ?_⟩
  intro C hC
  exact H.2 ((originalAdmissible_iff p C hp0).1 hC)

noncomputable def originalConstant (p : ℝ) : ℝ := sInf {C : ℝ | OriginalAdmissible p C}

theorem originalConstant_eq (p : ℝ) (hp : 1 ≤ p) :
    originalConstant p = Real.rpow 3 (1/p) := (original_isLeast p hp).csInf_eq

end FarmerJohnson.K33

#print axioms FarmerJohnson.K33.ordinaryScalarDenominator_eq
#print axioms FarmerJohnson.K33.listOrdinaryDenominator_eq
#print axioms FarmerJohnson.K33.originalAdmissible_iff
#print axioms FarmerJohnson.K33.original_isLeast
#print axioms FarmerJohnson.K33.originalConstant_eq
