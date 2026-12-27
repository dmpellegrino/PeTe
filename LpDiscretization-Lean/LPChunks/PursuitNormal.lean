import LPChunks.Main10

open scoped BigOperators

namespace PTInterlace

/-- The normal equation for an arbitrary preprojection vector.
Unlike the balancing projection, the input need not lie in the
unit ball. No upper bound on the multiplier is imposed. -/
theorem pursuit_moment_multiplier
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {M : ℕ} (H : E →ₗ[ℝ] (Fin M → ℝ)) (Q T : ℝ) (a v : E)
    (hQ : 2 ≤ Q) (hT : 0 < T)
    (hv : v ∈ momentSublevel H Q T)
    (hm : ‖a-v‖ = ⨅ w : momentSublevel H Q T, ‖a-(w : E)‖) :
    ∃ lam : ℝ, 0 ≤ lam ∧
      innerₗ E (a-v) = lam • momentGradient H Q v ∧
      lam*T = @inner ℝ E _ (a-v) v ∧
      ((∑ j : Fin M, |H v j|^Q) < T → lam = 0) := by
  let C := momentSublevel H Q T
  let F : E → ℝ := fun x => (∑ j : Fin M, |H x j|^Q)/Q
  let p : E →ₗ[ℝ] ℝ := innerₗ E (a-v)
  let g := momentGradient H Q v
  have hQ0 : 0 < Q := by linarith
  have hc : Convex ℝ C := momentSublevel_convex H Q T (by linarith)
  have hs := (norm_eq_iInf_iff_real_inner_le_zero hc hv).1 hm
  have hs' : ∀ x, F x ≤ T/Q → p (x-v) ≤ 0 := by
    intro x hx
    have hx' : x ∈ C := by
      change (∑ j : Fin M, |H x j|^Q) ≤ T
      exact (div_le_div_iff_of_pos_right hQ0).mp hx
    exact hs x hx'
  have hder : ∀ w, HasDerivAt (fun t : ℝ => F (v+t • w)) (g w) 0 :=
    fun w => moment_direction_deriv H Q v w hQ
  have hfeas : (∑ j : Fin M, |H v j|^Q) ≤ T := hv
  rcases lt_or_eq_of_le hfeas with hlt | heq
  · have hp : p = 0 := inactive_normal_zero F p v (T/Q)
      (div_lt_div_of_pos_right hlt hQ0)
      (fun w => (hder w).continuousAt) hs'
    have hpv : @inner ℝ E _ (a-v) v = 0 := LinearMap.congr_fun hp v
    refine ⟨0, le_rfl, ?_, ?_, fun _ => rfl⟩
    · change p = 0 • g
      simpa using hp
    · simp [hpv]
  · have hgv : g v = T := (momentGradient_euler H Q v hQ).trans heq
    have hact : F v = T/Q := by dsimp [F]; rw [heq]
    obtain ⟨lam, hlam, hp⟩ := active_normal_multiple F g p v (T/Q)
      hact (by rw [hgv]; exact hT) hder hs'
    have he : lam*T = @inner ℝ E _ (a-v) v := by
      have hh := LinearMap.congr_fun hp v
      change p v = lam * g v at hh
      rw [hgv] at hh
      exact hh.symm
    refine ⟨lam, hlam, hp, he, ?_⟩
    intro h
    rw [heq] at h
    exact (lt_irrefl _ h).elim

/-- The concrete scalar coefficient in the normal equation has
modulus equal to the (Q-1)-st absolute power. -/
theorem pursuit_gradient_abs (Q x : ℝ) (hQ : 2 ≤ Q) :
    |(|x|^(Q-2))*x| = |x|^(Q-1) := by
  rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg x) _)]
  by_cases hx : x = 0
  · have h : Q-1 ≠ 0 := by linarith
    simp [hx, Real.zero_rpow h]
  · have hp : 0 < |x| := abs_pos.mpr hx
    calc
      |x|^(Q-2)*|x| = |x|^(Q-2)*|x|^(1 : ℝ) := by rw [Real.rpow_one]
      _ = |x|^((Q-2)+1) := (Real.rpow_add hp _ _).symm
      _ = _ := by congr 1; ring

/-- The conjugate power of the scalar gradient is the original
Q-power. This is the key exact identity for the dual norm. -/
theorem pursuit_gradient_conjugate_power (Q x : ℝ) (hQ : 2 ≤ Q) :
    |(|x|^(Q-2))*x|^(Q/(Q-1)) = |x|^Q := by
  rw [pursuit_gradient_abs Q x hQ, ← Real.rpow_mul (abs_nonneg x)]
  have he : (Q-1)*(Q/(Q-1)) = Q := by
    field_simp [show Q-1 ≠ 0 by linarith]
  rw [he]

#print axioms pursuit_moment_multiplier
#print axioms pursuit_gradient_abs
#print axioms pursuit_gradient_conjugate_power

end PTInterlace

