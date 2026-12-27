import LPChunks.PartialColoringFinite

open scoped BigOperators

namespace PTHeight

/-- A finite family needs only the finite walk theorem. In particular
there is no import of the arbitrary-family compactness extension. -/
theorem rooted_finite_signed {I : Type*} [Fintype I] (M : ℕ)
    (v : I → EuclideanSpace ℝ (Fin M)) (lam : I → ℝ)
    (hlam : ∀ j, 0 ≤ lam j)
    (hbudget : (∑ j, Real.exp (-(lam j)^2/16)) ≤ (M:ℝ)/16) :
    ∃ x : Fin M → ℝ, (∀ i, -1 ≤ x i ∧ x i ≤ 1) ∧
      x ∈ PTColoring.saturated M ∧
      ∀ j, |∑ i : Fin M, x i*v j i| ≤ lam j*‖v j‖ := by
  classical
  obtain ⟨x,hx,hs,hd⟩ :=
    PTColoring.lovett_meka_finite M Finset.univ v lam
      (fun j _ => hlam j) hbudget
  exact ⟨x,hx,hs,fun j => hd j (Finset.mem_univ j)⟩

#print axioms rooted_finite_signed

end PTHeight

