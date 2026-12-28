import FarmerJohnson.K33Metric
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Two equilateral triangles in orthogonal coordinate planes of the
real four-dimensional Euclidean space. Each vertex is at radius
√(1/2); the six same-side distances are √(3/2), while all nine
cross-side distances are one. -/

open scoped BigOperators

namespace FarmerJohnson.K33

noncomputable def triangleCoords (r h : ℝ) : Fin 6 → Fin 4 → ℝ :=
  ![![r, 0, 0, 0], ![-r/2, h, 0, 0], ![-r/2, -h, 0, 0],
    ![0, 0, r, 0], ![0, 0, -r/2, h], ![0, 0, -r/2, -h]]

noncomputable def triangleSquaredDistance (i j : Fin 6) : ℝ :=
  if i = j then 0 else if i.val / 3 = j.val / 3 then 3/2 else 1

set_option maxHeartbeats 1000000 in
/-- The coordinate squared-distance identity, proved for arbitrary
radii satisfying the two square relations. -/

theorem triangleCoords_dist_sq (r h : ℝ)
    (hr : r^2 = 1/2) (hh : h^2 = 3/8) (i j : Fin 6) :
    (∑ k : Fin 4, (triangleCoords r h i k - triangleCoords r h j k)^2)
      = triangleSquaredDistance i j := by
  fin_cases i <;> fin_cases j <;>
    norm_num [triangleCoords, triangleSquaredDistance, Fin.sum_univ_succ] <;>
    (ring_nf at *; linarith)

/-- The actual Euclidean-space map, given by the six coordinate rows. -/
noncomputable def triangleMap (i : Fin 6) : EuclideanSpace ℝ (Fin 4) :=
  (EuclideanSpace.equiv (Fin 4) ℝ).symm
    (triangleCoords (Real.sqrt (1/2)) (Real.sqrt (3/8)) i)

theorem triangleMap_dist_sq (i j : Fin 6) :
    dist (triangleMap i) (triangleMap j)^2 = triangleSquaredDistance i j := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  simp only [Real.dist_eq, sq_abs]
  change (∑ k : Fin 4,
    (triangleCoords (Real.sqrt (1/2)) (Real.sqrt (3/8)) i k -
      triangleCoords (Real.sqrt (1/2)) (Real.sqrt (3/8)) j k)^2) = _
  exact triangleCoords_dist_sq _ _ (Real.sq_sqrt (by norm_num)) (Real.sq_sqrt (by norm_num)) i j

theorem triangleMap_same_dist_sq {i j : Fin 6} (hne : i ≠ j)
    (hs : i.val / 3 = j.val / 3) :
    dist (triangleMap i) (triangleMap j)^2 = 3/2 := by
  rw [triangleMap_dist_sq]
  simp [triangleSquaredDistance, hne, hs]

theorem triangleMap_cross_dist_sq {i j : Fin 6} (hs : i.val / 3 ≠ j.val / 3) :
    dist (triangleMap i) (triangleMap j)^2 = 1 := by
  have hne : i ≠ j := fun h => hs (congrArg (fun k : Fin 6 => k.val / 3) h)
  rw [triangleMap_dist_sq]
  simp [triangleSquaredDistance, hne, hs]

theorem triangleMap_same_dist {i j : Fin 6} (hne : i ≠ j)
    (hs : i.val / 3 = j.val / 3) :
    dist (triangleMap i) (triangleMap j) = Real.sqrt (3/2) := by
  rw [← triangleMap_same_dist_sq hne hs, Real.sqrt_sq_eq_abs, abs_of_nonneg dist_nonneg]

theorem triangleMap_cross_dist {i j : Fin 6} (hs : i.val / 3 ≠ j.val / 3) :
    dist (triangleMap i) (triangleMap j) = 1 := by
  have h := triangleMap_cross_dist_sq hs
  nlinarith [dist_nonneg (x := triangleMap i) (y := triangleMap j)]

theorem triangleMap_contraction (i j : Fin 6) :
    dist (triangleMap i) (triangleMap j) ≤ (graphDist i j : ℝ) := by
  by_cases he : i = j
  · subst j
    simp [graphDist]
  by_cases hs : i.val / 3 = j.val / 3
  · have h := triangleMap_same_dist_sq he hs
    simp only [graphDist, if_neg he, if_pos hs, Nat.cast_ofNat]
    nlinarith [dist_nonneg (x := triangleMap i) (y := triangleMap j)]
  · simp only [graphDist, if_neg he, if_neg hs, Nat.cast_one]
    rw [triangleMap_cross_dist hs]

theorem triangleMap_lipschitz : LipschitzWith 1 (fun v : Vertex => triangleMap v.idx) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simpa only [NNReal.coe_one, one_mul, vertex_dist] using triangleMap_contraction x.idx y.idx

end FarmerJohnson.K33

#print axioms FarmerJohnson.K33.triangleCoords_dist_sq
#print axioms FarmerJohnson.K33.triangleMap_dist_sq
#print axioms FarmerJohnson.K33.triangleMap_same_dist_sq
#print axioms FarmerJohnson.K33.triangleMap_cross_dist_sq
#print axioms FarmerJohnson.K33.triangleMap_same_dist
#print axioms FarmerJohnson.K33.triangleMap_cross_dist
#print axioms FarmerJohnson.K33.triangleMap_contraction
#print axioms FarmerJohnson.K33.triangleMap_lipschitz
