import LPChunks.PursuitProjection

open scoped BigOperators

namespace PTInterlace

/-- The coordinate map built directly from the rows of the pursuit. -/
def pursuitMomentMap {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {M : ℕ} (G : Fin M → E) :
    E →ₗ[ℝ] (Fin M → ℝ) where
  toFun x j := @inner ℝ E _ (G j) x
  map_add' x y := by
    funext j
    exact inner_add_right _ _ _
  map_smul' c x := by
    funext j
    exact real_inner_smul_right _ _ _

/-- The moment constraint is closed, even without injectivity of
the coordinate map. Thus it is complete in a complete Hilbert space. -/
theorem pursuit_moment_closed {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {M : ℕ} (G : Fin M → E)
    (Q T : ℝ) (hQ : 0 ≤ Q) :
    IsClosed (momentSublevel (pursuitMomentMap G) Q T) := by
  have hc : Continuous (fun x : E =>
      ∑ j : Fin M, |@inner ℝ E _ (G j) x|^Q) := by
    apply continuous_finset_sum
    intro j _
    have hi : Continuous (fun x : E => @inner ℝ E _ (G j) x) :=
      continuous_const.inner continuous_id
    exact (Real.continuous_rpow_const hQ).comp hi.abs
  change IsClosed {x : E | (∑ j : Fin M, |@inner ℝ E _ (G j) x|^Q) ≤ T}
  exact isClosed_le hc continuous_const

/-- The finite terminal pursuit has no separate hypothesis about
projection existence, completeness of the sublevel, or the normal
representation. A Hilbert space and an initially feasible test suffice. -/
theorem pursuit_complete_terminates {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {M : ℕ}
    (G : Fin M → E) (Q R e : ℝ)
    (hQ : 2 ≤ Q) (hR : 0 < R) (he : 0 < e)
    (hG : ∀ j, ‖G j‖ ≤ 1)
    (x : momentSublevel (pursuitMomentMap G) Q (R^Q)) :
    ∃ (n : ℕ) (y : momentSublevel (pursuitMomentMap G) Q (R^Q)),
      finiteDescentChain
        (constrainedMove (momentSublevel (pursuitMomentMap G) Q (R^Q))
          G (pursuitDualCost Q) e R) n x y ∧
      (∀ i, |@inner ℝ E _ (y : E) (G i)| ≤ e) ∧
      ‖(y : E)‖^2+(n : ℝ)*e^2 ≤ ‖(x : E)‖^2 := by
  exact pursuit_moment_terminates (pursuitMomentMap G) G Q R e
    hQ hR he (fun _ _ => rfl) hG
    (pursuit_moment_closed G Q (R^Q) (by linarith)).isComplete x

#print axioms pursuit_moment_closed
#print axioms pursuit_complete_terminates

end PTInterlace

