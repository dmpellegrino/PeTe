import LPChunks.GraphEntropy
import LPChunks.PairedDiscrepancy

open scoped BigOperators

namespace PTProfileEnergy

/-- Cauchy--Schwarz converts the sum of record energies into a
bound on the sum of their norms. No disjointness is assumed here. -/
theorem record_norm_sum {C : Type*} [Fintype C]
    (a : C → ℝ) :
    (∑ c, a c)^2 ≤ (Fintype.card C : ℝ) * ∑ c, (a c)^2 := by
  classical
  simpa only [one_mul, one_pow, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one] using
    (Finset.sum_mul_sq_le_sq_mul_sq (s := (Finset.univ : Finset C))
      (f := fun _ : C => (1 : ℝ)) (g := a))

/-- Combine a certified record count and an energy estimate.
The geometric record construction is a separate obligation. -/
theorem record_count_energy {C : Type*} [Fintype C]
    (a : C → ℝ) (N E : ℝ)
    (hN : (Fintype.card C : ℝ) ≤ N)
    (hE : (∑ c, (a c)^2) ≤ E) :
    (∑ c, a c)^2 ≤ N*E := by
  have hs : 0 ≤ ∑ c, (a c)^2 :=
    Finset.sum_nonneg (fun c _ => sq_nonneg (a c))
  have hn : 0 ≤ N := (Nat.cast_nonneg _).trans hN
  exact (record_norm_sum a).trans
    ((mul_le_mul_of_nonneg_right hN hs).trans
      (mul_le_mul_of_nonneg_left hE hn))

#print axioms record_norm_sum
#print axioms record_count_energy

end PTProfileEnergy

