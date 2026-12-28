import FarmerJohnson.K33Definitions

/-! Six explicit scalar contractions of the complete bipartite graph
K(3,3). Each vertex is distinguished in one test: its value is -1,
its two companions on the same side have value +1, and the opposite
side has value zero. For every pair of distinct vertices, its two
anchored tests attain exactly its graph distance. Consequently the
sum of the six weighted scalar energies dominates twice the graph
energy, giving the universal weighted factor 3. -/

open scoped BigOperators
namespace FarmerJohnson.K33

/-- Integer-valued scalar test, with distinguishable vertex s. -/
def testInt (s i : Fin 6) : ℤ :=
  if i = s then -1 else if (i.val < 3 ↔ s.val < 3) then 1 else 0

def scalarTest (s i : Fin 6) : ℝ := testInt s i

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem testInt_contraction :
    ∀ s i j : Fin 6, |testInt s i-testInt s j| ≤ (graphDist i j : ℤ) := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem testInt_anchor :
    ∀ i j : Fin 6, |testInt i i-testInt i j| = (graphDist i j : ℤ) := by decide

set_option maxRecDepth 10000 in
private theorem graphDist_symm_test :
    ∀ i j : Fin 6, graphDist i j = graphDist j i := by decide

set_option maxRecDepth 10000 in
private theorem graphDist_diag_test :
    ∀ i : Fin 6, graphDist i i = 0 := by decide

/-- Every distinguished-vertex test is a contraction. -/
theorem scalarTest_contraction (s : Fin 6) : ScalarContraction (scalarTest s) := by
  intro i j
  change |(testInt s i:ℝ)-(testInt s j:ℝ)| ≤ (graphDist i j:ℝ)
  exact_mod_cast testInt_contraction s i j

/-- The test at a vertex realizes the exact distances from that vertex. -/
theorem scalarTest_anchor (i j : Fin 6) :
    |scalarTest i i-scalarTest i j| = (graphDist i j:ℝ) := by
  change |(testInt i i:ℝ)-(testInt i j:ℝ)| = (graphDist i j:ℝ)
  exact_mod_cast testInt_anchor i j

/-- Two anchored tests give twice the graph distance to the pth power;
the other four tests contribute nonnegative terms. -/
theorem two_graph_power_le_sum (p : ℝ) (hp : 0 < p) (i j : Fin 6) :
    2 * Real.rpow (graphDist i j : ℝ) p ≤
      ∑ s : Fin 6, Real.rpow |scalarTest s i-scalarTest s j| p := by
  by_cases hij : i = j
  · subst j
    rw [graphDist_diag_test, Nat.cast_zero]
    rw [show Real.rpow 0 p = 0 from Real.zero_rpow hp.ne', mul_zero]
    exact Finset.sum_nonneg fun s hs => Real.rpow_nonneg (abs_nonneg _) _
  · have hj : |scalarTest j i-scalarTest j j| = (graphDist i j:ℝ) := by
      rw [abs_sub_comm, scalarTest_anchor, graphDist_symm_test]
    have hsum := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ ({i,j} : Finset (Fin 6)))
      (f := fun s => Real.rpow |scalarTest s i-scalarTest s j| p)
      (fun s _ _ => Real.rpow_nonneg (abs_nonneg _) _)
    have hmem : i ∉ ({j} : Finset (Fin 6)) := by simpa using hij
    rw [Finset.sum_insert hmem, Finset.sum_singleton, scalarTest_anchor, hj] at hsum
    linarith

/-- Pointwise form with division by two. -/
theorem graph_power_le_half_sum (p : ℝ) (hp : 0 < p) (i j : Fin 6) :
    Real.rpow (graphDist i j:ℝ) p ≤
      (∑ s : Fin 6, Real.rpow |scalarTest s i-scalarTest s j| p)/2 := by
  linarith [two_graph_power_le_sum p hp i j]

/-- Uniform weighted upper estimate. It actually holds for every p>0,
so in particular for the metric p-summing range p≥1. -/
theorem numerator_le_three_denominator_pos
    (w : Fin 6 → Fin 6 → ℝ) (hw : ∀ i j, 0 ≤ w i j) (p : ℝ) (hp : 0 < p) :
    numerator w p ≤ 3 * denominator w p := by
  have hsum : 2 * numerator w p ≤ ∑ s : Fin 6, scalarSum w p (scalarTest s) := by
    unfold numerator scalarSum
    calc
      _ = ∑ i : Fin 6, ∑ j : Fin 6, w i j * (2 * Real.rpow (graphDist i j:ℝ) p) := by
        simp only [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        apply Finset.sum_congr rfl
        intro j hj
        ring
      _ ≤ ∑ i : Fin 6, ∑ j : Fin 6,
          w i j * (∑ s : Fin 6, Real.rpow |scalarTest s i-scalarTest s j| p) := by
        apply Finset.sum_le_sum
        intro i hi
        apply Finset.sum_le_sum
        intro j hj
        exact mul_le_mul_of_nonneg_left (two_graph_power_le_sum p hp i j) (hw i j)
      _ = ∑ i : Fin 6, ∑ s : Fin 6, ∑ j : Fin 6,
          w i j * Real.rpow |scalarTest s i-scalarTest s j| p := by
        simp only [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        rw [Finset.sum_comm]
      _ = ∑ s : Fin 6, ∑ i : Fin 6, ∑ j : Fin 6,
          w i j * Real.rpow |scalarTest s i-scalarTest s j| p := Finset.sum_comm
  have htotal : (∑ s : Fin 6, scalarSum w p (scalarTest s)) ≤
      6 * denominator w p := by
    calc
      _ ≤ ∑ s : Fin 6, denominator w p :=
        Finset.sum_le_sum fun s hs => denominator_ge_scalar w hw p hp
          (scalarTest s) (scalarTest_contraction s)
      _ = _ := by simp
  linarith

theorem numerator_le_three_denominator
    (w : Fin 6 → Fin 6 → ℝ) (hw : ∀ i j, 0 ≤ w i j) (p : ℝ) (hp : 1 ≤ p) :
    numerator w p ≤ 3 * denominator w p :=
  numerator_le_three_denominator_pos w hw p (by linarith)

end FarmerJohnson.K33

#print axioms FarmerJohnson.K33.scalarTest_contraction
#print axioms FarmerJohnson.K33.scalarTest_anchor
#print axioms FarmerJohnson.K33.two_graph_power_le_sum
#print axioms FarmerJohnson.K33.graph_power_le_half_sum
#print axioms FarmerJohnson.K33.numerator_le_three_denominator_pos
#print axioms FarmerJohnson.K33.numerator_le_three_denominator
