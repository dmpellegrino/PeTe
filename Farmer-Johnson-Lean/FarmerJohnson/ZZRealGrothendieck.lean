import FarmerJohnson.ZGrothRoundBound
import FarmerJohnson.GrothRademacherClip

/-! A fully proved finite real Grothendieck inequality with universal
constant 128, using only finite Rademacher moments, clipping and the
bounded all-rank supremum absorption. -/
noncomputable section
open scoped BigOperators

namespace FarmerJohnson.GrothProof
open GrothTrace GrothRound
variable {I J : Type*} [Fintype I] [Fintype J]

theorem radBilinear_eq (A : Matrix I J ℝ) {n : ℕ}
    (u : I → Fin n → ℝ) (v : J → Fin n → ℝ) :
    vectorBilinear A (fun i => radVec (u i)) (fun j => radVec (v j))
      = vectorBilinear A u v := by
  unfold vectorBilinear dot
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  rw [radVec_pair]

theorem rounded_unit_bound (A : Matrix I J ℝ) (n : ℕ)
    (u : I → Fin n → ℝ) (v : J → Fin n → ℝ)
    (hu : ∀ i, sqNorm (u i)≤1) (hv : ∀ j, sqNorm (v j)≤1) :
    |vectorBilinear A u v|≤64*signBilinearNorm A+vectorNorm A/2 := by
  rw [← radBilinear_eq]
  apply rounded_vector_bound A (fun i => radVec (u i)) (fun i => clipVec (u i)) (fun i => errVec (u i))
    (fun j => radVec (v j)) (fun j => clipVec (v j)) (fun j => errVec (v j))
  · intro i r
    unfold errVec
    ring
  · intro j r
    unfold errVec
    ring
  · intro j
    unfold sqNorm
    rw [radVec_sq]
    exact hv j
  · intro i
    exact (clipVec_sq_le (u i)).trans (hu i)
  · intro i
    exact errVec_sq_le (u i) (hu i)
  · intro j
    exact errVec_sq_le (v j) (hv j)
  · intro i r
    simpa [Fintype.card_fun, Fintype.card_bool] using clipVec_abs_le (u i) r
  · intro j r
    simpa [Fintype.card_fun, Fintype.card_bool] using clipVec_abs_le (v j) r

theorem vectorNorm_le_128 (A : Matrix I J ℝ) : vectorNorm A≤128*signBilinearNorm A :=
  absorb A (rounded_unit_bound A)

/-- Real finite Grothendieck inequality, with a non-sharp but absolute
constant sufficient for the manuscript's nonintegrality theorem. -/
theorem finiteGrothendieckBound128 (d : ℕ) : FiniteGrothendieckBound 128 I J d := by
  intro A u v hu hv
  exact (vectorNorm_fin_ge A u v hu hv).trans (vectorNorm_le_128 A)

end FarmerJohnson.GrothProof

#print axioms FarmerJohnson.GrothProof.radBilinear_eq
#print axioms FarmerJohnson.GrothProof.rounded_unit_bound
#print axioms FarmerJohnson.GrothProof.vectorNorm_le_128
#print axioms FarmerJohnson.GrothProof.finiteGrothendieckBound128
