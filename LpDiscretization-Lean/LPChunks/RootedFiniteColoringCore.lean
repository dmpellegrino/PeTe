import LPChunks.RootedScalarDifference
import LPChunks.RootedFiniteRawWeights

open scoped BigOperators

namespace PTHeight

set_option maxHeartbeats 40000
set_option synthInstance.maxHeartbeats 2000

-- Run 399: timeout at 1800s; no Lean diagnostics, 43 dependencies and 342 cached reports.
-- Isolate each declaration in its own compiled module and remove the unused
-- PairedDiscrepancy import from the raw coloring proof.

/-- Apply the certified partial coloring once to the finite sum of
the band tests and the exact constraints. -/
theorem rooted_finite_coloring {B C : Type*} [Fintype B] [Fintype C]
    (M : ℕ) (v : B → EuclideanSpace ℝ (Fin M))
    (u : C → EuclideanSpace ℝ (Fin M)) (lam : B → ℝ)
    (hlam : ∀ b, 0 ≤ lam b)
    (hb : (∑ b, Real.exp (-(lam b)^2/16)) ≤ (M:ℝ)/64)
    (hc : (Fintype.card C:ℝ) ≤ (M:ℝ)/64) :
    ∃ w : Fin M → ℝ, (∀ i, 0 ≤ w i ∧ w i ≤ 2) ∧
      4*((Finset.univ.filter (fun i : Fin M => w i ≠ 0)).card) ≤ 3*M ∧
      (∀ c, (∑ i : Fin M, w i*u c i) = ∑ i : Fin M, u c i) ∧
      (∀ b, |(∑ i : Fin M, w i*v b i) - (∑ i : Fin M, v b i)| ≤
        lam b*‖v b‖) := by
  classical
  obtain ⟨w, hw, hs, hd⟩ := rooted_finite_raw_weights M v u lam hlam hb hc
  refine ⟨w, hw, hs, ?_, ?_⟩
  · intro c
    have h := hd (Sum.inr c)
    change |∑ i : Fin M, (w i-1)*u c i| ≤ (0:ℝ)*‖u c‖ at h
    rw [rooted_scalar_weighted_difference M w (fun i => u c i), zero_mul] at h
    exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm h (abs_nonneg _)))
  · intro b
    have h := hd (Sum.inl b)
    change |∑ i : Fin M, (w i-1)*v b i| ≤ lam b*‖v b‖ at h
    rw [rooted_scalar_weighted_difference M w (fun i => v b i)] at h
    exact h

#print axioms rooted_finite_coloring

end PTHeight

