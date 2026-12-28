import FarmerJohnson.Initial

/-! Finite weighted Lipschitz summability tests on the six-point
complete bipartite graph. The powered test constant is modeled without
division, and the scalar denominator is an actual real supremum. -/

open scoped BigOperators
namespace FarmerJohnson.K33

def ScalarContraction (g : Fin 6 → ℝ) : Prop :=
  ∀ i j : Fin 6, |g i - g j| ≤ (graphDist i j : ℝ)

noncomputable def numerator (w : Fin 6 → Fin 6 → ℝ) (p : ℝ) : ℝ :=
  ∑ i : Fin 6, ∑ j : Fin 6, w i j * Real.rpow (graphDist i j : ℝ) p

noncomputable def scalarSum (w : Fin 6 → Fin 6 → ℝ)
    (p : ℝ) (g : Fin 6 → ℝ) : ℝ :=
  ∑ i : Fin 6, ∑ j : Fin 6, w i j * Real.rpow |g i - g j| p

def scalarValues (w : Fin 6 → Fin 6 → ℝ) (p : ℝ) : Set ℝ :=
  Set.range (fun g : {g : Fin 6 → ℝ // ScalarContraction g} => scalarSum w p g.val)

noncomputable def denominator (w : Fin 6 → Fin 6 → ℝ) (p : ℝ) : ℝ :=
  sSup (scalarValues w p)

noncomputable def sideWeights (i j : Fin 6) : ℝ :=
  if i.val < j.val ∧ i.val / 3 = j.val / 3 then 1 else 0

theorem zero_contraction : ScalarContraction (fun _ => 0) := by
  intro i j
  simp

theorem scalarValues_nonempty (w : Fin 6 → Fin 6 → ℝ) (p : ℝ) :
    (scalarValues w p).Nonempty :=
  ⟨_, ⟨⟨fun _ => 0, zero_contraction⟩, rfl⟩⟩

theorem sideWeights_nonneg (i j : Fin 6) : 0 ≤ sideWeights i j := by
  unfold sideWeights
  split <;> norm_num

theorem numerator_nonneg (w : Fin 6 → Fin 6 → ℝ)
    (hw : ∀ i j, 0 ≤ w i j) (p : ℝ) : 0 ≤ numerator w p := by
  unfold numerator
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    mul_nonneg (hw i j) (Real.rpow_nonneg (by positivity) _)

theorem scalarSum_nonneg (w : Fin 6 → Fin 6 → ℝ)
    (hw : ∀ i j, 0 ≤ w i j) (p : ℝ) (g : Fin 6 → ℝ) :
    0 ≤ scalarSum w p g := by
  unfold scalarSum
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    mul_nonneg (hw i j) (Real.rpow_nonneg (abs_nonneg _) _)

theorem scalarSum_le_numerator (w : Fin 6 → Fin 6 → ℝ)
    (hw : ∀ i j, 0 ≤ w i j) (p : ℝ) (hp : 0 ≤ p)
    (g : Fin 6 → ℝ) (hg : ScalarContraction g) :
    scalarSum w p g ≤ numerator w p := by
  unfold scalarSum numerator
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (abs_nonneg _) (hg i j) hp) (hw i j)

theorem scalarValues_bddAbove (w : Fin 6 → Fin 6 → ℝ)
    (hw : ∀ i j, 0 ≤ w i j) (p : ℝ) (hp : 0 ≤ p) :
    BddAbove (scalarValues w p) := by
  refine ⟨numerator w p, ?_⟩
  rintro _ ⟨g, rfl⟩
  exact scalarSum_le_numerator w hw p hp g.val g.property

theorem denominator_ge_scalar (w : Fin 6 → Fin 6 → ℝ)
    (hw : ∀ i j, 0 ≤ w i j) (p : ℝ) (hp : 0 < p)
    (g : Fin 6 → ℝ) (hg : ScalarContraction g) :
    scalarSum w p g ≤ denominator w p :=
  le_csSup (scalarValues_bddAbove w hw p hp.le) ⟨⟨g, hg⟩, rfl⟩

theorem denominator_le (w : Fin 6 → Fin 6 → ℝ) (p : ℝ) (C : ℝ)
    (h : ∀ g, ScalarContraction g → scalarSum w p g ≤ C) :
    denominator w p ≤ C := by
  unfold denominator
  apply csSup_le (scalarValues_nonempty w p)
  rintro _ ⟨g, rfl⟩
  exact h g.val g.property

theorem denominator_nonneg (w : Fin 6 → Fin 6 → ℝ)
    (hw : ∀ i j, 0 ≤ w i j) (p : ℝ) (hp : 0 < p) :
    0 ≤ denominator w p :=
  (scalarSum_nonneg w hw p _).trans
    (denominator_ge_scalar w hw p hp _ zero_contraction)

theorem denominator_le_numerator (w : Fin 6 → Fin 6 → ℝ)
    (hw : ∀ i j, 0 ≤ w i j) (p : ℝ) (hp : 0 ≤ p) :
    denominator w p ≤ numerator w p :=
  denominator_le w p _ (fun g hg => scalarSum_le_numerator w hw p hp g hg)

end FarmerJohnson.K33

#print axioms FarmerJohnson.K33.zero_contraction
#print axioms FarmerJohnson.K33.scalarValues_nonempty
#print axioms FarmerJohnson.K33.sideWeights_nonneg
#print axioms FarmerJohnson.K33.numerator_nonneg
#print axioms FarmerJohnson.K33.scalarSum_nonneg
#print axioms FarmerJohnson.K33.scalarSum_le_numerator
#print axioms FarmerJohnson.K33.scalarValues_bddAbove
#print axioms FarmerJohnson.K33.denominator_ge_scalar
#print axioms FarmerJohnson.K33.denominator_le
#print axioms FarmerJohnson.K33.denominator_nonneg
#print axioms FarmerJohnson.K33.denominator_le_numerator
