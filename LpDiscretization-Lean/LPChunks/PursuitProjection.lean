import LPChunks.PursuitDualAssembly
import LPChunks.ConstrainedPursuit

open scoped BigOperators

namespace PTInterlace

/-- An actual metric projection, with the exact vector normal and
dual cost required by the descent procedure. Completeness of the
moment sublevel is stated explicitly. -/
theorem pursuit_projection_normal
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {M : ℕ} (H : E →ₗ[ℝ] (Fin M → ℝ)) (G : Fin M → E)
    (Q R : ℝ) (a : E)
    (hQ : 2 ≤ Q) (hR : 0 < R)
    (hH : ∀ w j, H w j = @inner ℝ E _ (G j) w)
    (hcomplete : IsComplete (momentSublevel H Q (R^Q))) :
    ∃ v ∈ momentSublevel H Q (R^Q), ∃ b : Fin M → ℝ,
      a-v = ∑ j, b j • G j ∧
      @inner ℝ E _ v (a-v) = R*pursuitDualCost Q b := by
  have hT : 0 < R^Q := Real.rpow_pos_of_pos hR _
  have hQ0 : 0 < Q := by linarith
  have hc := momentSublevel_convex H Q (R^Q) (show 1 ≤ Q by linarith)
  have hz := momentSublevel_zero H Q (R^Q) hQ0 hT.le
  obtain ⟨v,hv,hm,_⟩ := convex_projection_exists
    (momentSublevel H Q (R^Q)) ⟨0,hz⟩ hcomplete hc a
  obtain ⟨lam,hlam,hn,he,hcomp⟩ :=
    pursuit_moment_multiplier H Q (R^Q) a v hQ hT hv hm
  let b : Fin M → ℝ := fun j => lam*(|H v j|^(Q-2)*H v j)
  refine ⟨v,hv,b,pursuit_normal_vector H G Q lam a v hH hn,?_⟩
  have hd := pursuit_dual_cost_exact Q R lam (H v) hQ hR hlam hv hcomp
  calc
    _ = @inner ℝ E _ (a-v) v := real_inner_comm _ _
    _ = lam*R^Q := he.symm
    _ = R*pursuitDualCost Q b := hd.symm

/-- Termination with the actual normal cost, rather than assuming
existence of a normal representation for each step. -/
theorem pursuit_moment_terminates
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {M : ℕ} (H : E →ₗ[ℝ] (Fin M → ℝ)) (G : Fin M → E)
    (Q R e : ℝ) (hQ : 2 ≤ Q) (hR : 0 < R) (he : 0 < e)
    (hH : ∀ w j, H w j = @inner ℝ E _ (G j) w)
    (hG : ∀ j, ‖G j‖ ≤ 1)
    (hcomplete : IsComplete (momentSublevel H Q (R^Q)))
    (x : momentSublevel H Q (R^Q)) :
    ∃ (n : ℕ) (y : momentSublevel H Q (R^Q)),
      finiteDescentChain
        (constrainedMove (momentSublevel H Q (R^Q)) G (pursuitDualCost Q) e R) n x y ∧
      (∀ i, |@inner ℝ E _ (y : E) (G i)| ≤ e) ∧
      ‖(y : E)‖^2+(n : ℝ)*e^2 ≤ ‖(x : E)‖^2 := by
  apply constrained_pursuit_terminates
    (momentSublevel H Q (R^Q)) G (pursuitDualCost Q) e R he hR.le hG _ _ x
  · intro b
    exact Real.rpow_nonneg
      (Finset.sum_nonneg (fun j _ => Real.rpow_nonneg (abs_nonneg (b j)) _)) _
  · intro z i _
    obtain ⟨v,hv,b,hvec,hcost⟩ := pursuit_projection_normal H G Q R
      ((z : E)-(@inner ℝ E _ (z : E) (G i)) • G i)
      hQ hR hH hcomplete
    exact ⟨⟨v,hv⟩,b,hvec,hcost⟩

#print axioms pursuit_projection_normal
#print axioms pursuit_moment_terminates

end PTInterlace

