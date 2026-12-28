import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-! First finite lemmas for Pellegrino–Teixeira, arXiv:2611.36010.
The manuscript Farmer_Johnson_Preto.tex uses K_{3,3} in the section
"Six points and the conjugate-exponent test". This file only starts the
finite metric and the special case p = 2 of the scalar-test estimate. -/

namespace FarmerJohnson

/-- Graph distance on the complete bipartite graph K_{3,3};
the two sides are Fin 6 indices 0,1,2 and 3,4,5. -/
def graphDist (i j : Fin 6) : ℕ :=
  if i = j then 0 else if i.val / 3 = j.val / 3 then 2 else 1

set_option maxRecDepth 10000 in
theorem graphDist_symm : ∀ i j : Fin 6, graphDist i j = graphDist j i := by
  decide

set_option maxRecDepth 10000 in
theorem graphDist_zero_iff : ∀ i j : Fin 6, graphDist i j = 0 ↔ i = j := by
  decide

set_option maxRecDepth 10000 in
theorem graphDist_triangle : ∀ i j k : Fin 6,
    graphDist i k ≤ graphDist i j + graphDist j k := by
  decide

/-- For three ordered scalar values the pairwise squared differences
have sum at most twice the squared range. -/
theorem three_sq_le (a b c : ℝ) (hab : a ≤ b) (hbc : b ≤ c) :
    (b-a)^2 + (c-b)^2 + (c-a)^2 ≤ 2*(c-a)^2 := by
  have hp := mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hbc)
  nlinarith

/-- The sum of both side ranges is at most two by the cross-edge constraints. -/
theorem sum_ranges_le_two (a c d f : ℝ)
    (hcd : c-d ≤ 1) (hfa : f-a ≤ 1) :
    (c-a) + (f-d) ≤ 2 := by
  linarith

/-- The scalar denominator bound in the six same-side pairs test, for p = 2.
The six values are ordered separately on each side. -/
theorem scalar_six_pairs_p2 (a b c d e f : ℝ)
    (hab : a ≤ b) (hbc : b ≤ c) (hde : d ≤ e) (hef : e ≤ f)
    (hcd : c-d ≤ 1) (hfa : f-a ≤ 1) :
    (b-a)^2 + (c-b)^2 + (c-a)^2 +
    (e-d)^2 + (f-e)^2 + (f-d)^2 ≤ 8 := by
  have hp := three_sq_le a b c hab hbc
  have hq := three_sq_le d e f hde hef
  have hP : 0 ≤ c-a := sub_nonneg.mpr (hab.trans hbc)
  have hQ : 0 ≤ f-d := sub_nonneg.mpr (hde.trans hef)
  have hsum := sum_ranges_le_two a c d f hcd hfa
  have hn := mul_nonneg hP hQ
  have hsq := mul_nonneg (sub_nonneg.mpr hsum)
    (show 0 ≤ 2 + ((c-a)+(f-d)) by linarith)
  nlinarith

end FarmerJohnson

#print axioms FarmerJohnson.graphDist_symm
#print axioms FarmerJohnson.graphDist_zero_iff
#print axioms FarmerJohnson.graphDist_triangle
#print axioms FarmerJohnson.three_sq_le
#print axioms FarmerJohnson.sum_ranges_le_two
#print axioms FarmerJohnson.scalar_six_pairs_p2
