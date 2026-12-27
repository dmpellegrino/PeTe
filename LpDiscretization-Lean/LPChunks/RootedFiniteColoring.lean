import LPChunks.RootedFiniteColoringCore
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators

open scoped BigOperators

namespace PTHeight

set_option maxHeartbeats 200000

/-- Aggregate the discrepancies of the records of an individual test
after choosing the common multiplier. The residual is added only once. -/
theorem rooted_colored_test_bound {R : Type*} [Fintype R]
    (M : ℕ) (w : Fin M → ℝ) (v : R → EuclideanSpace ℝ (Fin M))
    (lam : R → ℝ) (L E residual err : ℝ)
    (hlam : ∀ r, 0 ≤ lam r)
    (hv : ∀ r, |(∑ i : Fin M, w i*v r i) - (∑ i : Fin M, v r i)| ≤
      lam r*‖v r‖)
    (hL : (∑ r, (lam r)^2) ≤ L)
    (hE : (∑ r, ‖v r‖^2) ≤ E) (hr : |residual| ≤ err) :
    |(∑ r, ((∑ i : Fin M, w i*v r i) - (∑ i : Fin M, v r i))) +
      residual| ≤ Real.sqrt (L*E)+err := by
  let d : R → ℝ := fun r => (∑ i : Fin M, w i*v r i) - (∑ i : Fin M, v r i)
  let a : R → ℝ := fun r => ‖v r‖
  have hs : |∑ r, d r| ≤ ∑ r, lam r*a r := by
    calc
      _ ≤ ∑ r, |d r| := by
        simpa only [Real.norm_eq_abs] using
          (norm_sum_le (Finset.univ : Finset R) d)
      _ ≤ _ := Finset.sum_le_sum (fun r _ => hv r)
  have hn : 0 ≤ ∑ r, lam r*a r :=
    Finset.sum_nonneg (fun r _ => mul_nonneg (hlam r) (norm_nonneg (v r)))
  have ha : 0 ≤ ∑ r, (a r)^2 :=
    Finset.sum_nonneg (fun r _ => sq_nonneg (a r))
  have hL0 : 0 ≤ L :=
    (Finset.sum_nonneg (fun r _ => sq_nonneg (lam r))).trans hL
  have hsq : (∑ r, lam r*a r)^2 ≤ L*E :=
    (Finset.sum_mul_sq_le_sq_mul_sq (s := (Finset.univ : Finset R)) (f := lam) (g := a)).trans
      ((mul_le_mul_of_nonneg_right hL ha).trans
        (mul_le_mul_of_nonneg_left hE hL0))
  have he := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_sq hn] at he
  exact (abs_add_le _ _).trans (add_le_add (hs.trans he) hr)

#print axioms rooted_colored_test_bound


/-- The sigma-index summation and coloring are checked abstractly before
the index is instantiated by a large concrete finite dictionary. -/
theorem rooted_indexed_coloring {B C : Type*} [Fintype B] [Fintype C]
    (R : B → Type*) [∀ b, Fintype (R b)] (M : ℕ)
    (v : ∀ b, R b → EuclideanSpace ℝ (Fin M))
    (u : C → EuclideanSpace ℝ (Fin M)) (lam : ∀ b, R b → ℝ)
    (hlam : ∀ b r, 0 ≤ lam b r)
    (hb : (∑ b, ∑ r : R b, Real.exp (-(lam b r)^2/16)) ≤ (M:ℝ)/64)
    (hc : (Fintype.card C:ℝ) ≤ (M:ℝ)/64) :
    ∃ w : Fin M → ℝ, (∀ i, 0 ≤ w i ∧ w i ≤ 2) ∧
      4*((Finset.univ.filter (fun i : Fin M => w i ≠ 0)).card) ≤ 3*M ∧
      (∀ c, (∑ i : Fin M, w i*u c i) = ∑ i : Fin M, u c i) ∧
      (∀ b r, |(∑ i : Fin M, w i*v b r i) - (∑ i : Fin M, v b r i)| ≤
        lam b r*‖v b r‖) := by
  classical
  let V : (Σ b, R b) → EuclideanSpace ℝ (Fin M) := fun q => v q.1 q.2
  let L : (Σ b, R b) → ℝ := fun q => lam q.1 q.2
  have hb' : (∑ q : (Σ b, R b), Real.exp (-(L q)^2/16)) ≤ (M:ℝ)/64 := by
    rw [Fintype.sum_sigma]
    exact hb
  obtain ⟨w,hw,hs,hu,hd⟩ := rooted_finite_coloring M V u L
    (fun q => hlam q.1 q.2) hb' hc
  exact ⟨w,hw,hs,hu,fun b r => hd ⟨b,r⟩⟩

#print axioms rooted_indexed_coloring

end PTHeight

