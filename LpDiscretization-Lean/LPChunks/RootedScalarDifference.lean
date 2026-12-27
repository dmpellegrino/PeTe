import LPChunks.RootedFiniteInputs

open scoped BigOperators

namespace PTHeight

set_option maxHeartbeats 40000
set_option synthInstance.maxHeartbeats 2000

theorem rooted_scalar_weighted_difference (M : ℕ) (w a : Fin M → ℝ) :
    (∑ i : Fin M, (w i-1)*a i) =
      (∑ i : Fin M, w i*a i) - (∑ i : Fin M, a i) := by
  simp only [sub_mul, one_mul, Finset.sum_sub_distrib]

#print axioms rooted_scalar_weighted_difference

end PTHeight

