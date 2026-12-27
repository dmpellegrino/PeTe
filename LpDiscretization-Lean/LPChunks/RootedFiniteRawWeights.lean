import LPChunks.RootedFiniteSigned
import LPChunks.RootedScalarOrientation
import LPChunks.RootedFiniteInputs

open scoped BigOperators

namespace PTHeight

theorem rooted_finite_raw_weights {B C : Type*} [Fintype B] [Fintype C]
    (M : ℕ) (v : B → EuclideanSpace ℝ (Fin M))
    (u : C → EuclideanSpace ℝ (Fin M)) (lam : B → ℝ)
    (hlam : ∀ b, 0 ≤ lam b)
    (hb : (∑ b, Real.exp (-(lam b)^2/16)) ≤ (M:ℝ)/64)
    (hc : (Fintype.card C:ℝ) ≤ (M:ℝ)/64) :
    let V : B ⊕ C → EuclideanSpace ℝ (Fin M) := Sum.elim v u
    let L : B ⊕ C → ℝ := Sum.elim lam (fun _ => 0)
    ∃ w : Fin M → ℝ, (∀ i, 0 ≤ w i ∧ w i ≤ 2) ∧
      4*((Finset.univ.filter (fun i : Fin M => w i ≠ 0)).card) ≤ 3*M ∧
      ∀ j : B ⊕ C,
        |∑ i : Fin M, (w i-1)*V j i| ≤ L j * ‖V j‖ := by
  intro V L
  have h := rooted_finite_threshold_inputs (C := C) M lam hlam hb hc
  have hsum : (∑ j, Real.exp (-(L j)^2/16)) ≤ (M:ℝ)/16 := by
    simpa only [tsum_fintype] using h.2.2
  obtain ⟨x,hx,hs,hd⟩ := rooted_finite_signed M V L h.1 hsum
  exact rooted_scalar_nonnegative_weights M (fun j i => V j i)
    (fun j => L j * ‖V j‖) x hx hs hd

#print axioms rooted_finite_raw_weights

end PTHeight

