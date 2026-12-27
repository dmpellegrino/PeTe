import LPChunks.PursuitNormal

open scoped BigOperators

namespace PTInterlace

/-- The finite-dimensional conjugate norm written in coordinates. -/
noncomputable def pursuitDualCost {M : ℕ} (Q : ℝ) (b : Fin M → ℝ) : ℝ :=
  (∑ j, |b j|^(Q/(Q-1)))^((Q-1)/Q)

/-- At a boundary point of the moment ball the normal coefficient
vector has exactly the required conjugate norm. In the interior
complementarity forces the multiplier to vanish. -/
theorem pursuit_dual_cost_exact {M : ℕ}
    (Q R lam : ℝ) (v : Fin M → ℝ)
    (hQ : 2 ≤ Q) (hR : 0 < R) (hlam : 0 ≤ lam)
    (hv : (∑ j, |v j|^Q) ≤ R^Q)
    (hcomp : (∑ j, |v j|^Q) < R^Q → lam = 0) :
    R * pursuitDualCost Q (fun j => lam * (|v j|^(Q-2)*v j)) =
      lam * R^Q := by
  have hQ0 : 0 < Q := by linarith
  have hQ1 : 0 < Q-1 := by linarith
  have hconj : 0 < Q/(Q-1) := div_pos hQ0 hQ1
  have hrec : 0 < (Q-1)/Q := div_pos hQ1 hQ0
  by_cases hz : lam = 0
  · simp [pursuitDualCost, hz, Real.zero_rpow (ne_of_gt hconj),
      Real.zero_rpow (ne_of_gt hrec)]
  · have he : (∑ j, |v j|^Q) = R^Q :=
      le_antisymm hv (le_of_not_gt (fun h => hz (hcomp h)))
    have hs : (∑ j, |lam * (|v j|^(Q-2)*v j)|^(Q/(Q-1))) =
        lam^(Q/(Q-1))*R^Q := by
      rw [← he, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [abs_mul, abs_of_nonneg hlam,
        Real.mul_rpow hlam (abs_nonneg _),
        pursuit_gradient_conjugate_power Q (v j) hQ]
    unfold pursuitDualCost
    rw [hs, Real.mul_rpow (Real.rpow_nonneg hlam _)
      (Real.rpow_nonneg hR.le _),
      ← Real.rpow_mul hlam, ← Real.rpow_mul hR.le]
    have h1 : (Q/(Q-1))*((Q-1)/Q) = 1 := by
      field_simp [ne_of_gt hQ0, ne_of_gt hQ1]
    have h2 : Q*((Q-1)/Q) = Q-1 := by
      field_simp [ne_of_gt hQ0]
    rw [h1, h2, Real.rpow_one]
    have h3 : R * R^(Q-1) = R^Q := by
      calc
        R * R^(Q-1) = R^(1:ℝ)*R^(Q-1) := by rw [Real.rpow_one]
        _ = R^(1+(Q-1)) := (Real.rpow_add hR _ _).symm
        _ = _ := by congr 1; ring
    calc
      R*(lam*R^(Q-1)) = lam*(R*R^(Q-1)) := by ring
      _ = _ := by rw [h3]

/-- Recover the vector normal from the equality of linear
functionals, using the concrete coordinate representation of H. -/
theorem pursuit_normal_vector
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {M : ℕ} (H : E →ₗ[ℝ] (Fin M → ℝ)) (G : Fin M → E)
    (Q lam : ℝ) (a v : E)
    (hH : ∀ w j, H w j = @inner ℝ E _ (G j) w)
    (hn : innerₗ E (a-v) = lam • momentGradient H Q v) :
    a-v = ∑ j, (lam*(|H v j|^(Q-2)*H v j)) • G j := by
  let z : E := a-v-∑ j, (lam*(|H v j|^(Q-2)*H v j)) • G j
  have hh := LinearMap.congr_fun hn z
  change @inner ℝ E _ (a-v) z =
    lam * ∑ j, (|H v j|^(Q-2)*H v j)*H z j at hh
  rw [Finset.mul_sum] at hh
  have hs : @inner ℝ E _
      (∑ j, (lam*(|H v j|^(Q-2)*H v j)) • G j) z =
      ∑ j, lam*((|H v j|^(Q-2)*H v j)*H z j) := by
    rw [sum_inner]
    apply Finset.sum_congr rfl
    intro j _
    rw [real_inner_smul_left, ← hH z j]
    ring
  have hz : @inner ℝ E _ z z = 0 := by
    change @inner ℝ E _
      (a-v-∑ j, (lam*(|H v j|^(Q-2)*H v j)) • G j) z = 0
    rw [inner_sub_left, hh, hs, sub_self]
  have hnz : ‖z‖^2 = 0 := by
    rw [real_inner_self_eq_norm_sq] at hz
    exact hz
  have hzero : z = 0 := norm_eq_zero.mp (by nlinarith only [hnz])
  exact sub_eq_zero.mp hzero

#print axioms pursuit_dual_cost_exact
#print axioms pursuit_normal_vector

end PTInterlace

