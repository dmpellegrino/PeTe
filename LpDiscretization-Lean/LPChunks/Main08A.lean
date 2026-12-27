import LPChunks.Main07
open scoped BigOperators


namespace PTInterlace
open scoped BigOperators

/-- Convexity of the absolute real power, obtained from the triangle
inequality and convexity of the real power on the nonnegative axis. -/
theorem abs_rpow_convex_step (Q x y a b : ℝ) (hQ : 1 ≤ Q)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1) :
    |a*x+b*y|^Q ≤ a*|x|^Q+b*|y|^Q := by
  have htri : |a*x+b*y| ≤ a*|x|+b*|y| := by
    calc
      _ ≤ |a*x| + |b*y| := abs_add_le _ _
      _ = _ := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  have hpow := Real.rpow_le_rpow (abs_nonneg (a*x+b*y)) htri
    (show 0 ≤ Q by linarith)
  have hc := (convexOn_rpow hQ).2
    (show |x| ∈ Set.Ici (0 : ℝ) from abs_nonneg x)
    (show |y| ∈ Set.Ici (0 : ℝ) from abs_nonneg y) ha hb hab
  exact hpow.trans (by simpa only [smul_eq_mul] using hc)

/-- The moment sublevel in the article, expressed using a finite family
of linear forms and the Q-th power rather than the Q-th root. -/
def momentSublevel {E : Type*} [AddCommGroup E] [Module ℝ E] {M : ℕ}
    (H : E →ₗ[ℝ] (Fin M → ℝ)) (Q T : ℝ) : Set E :=
  {x | (∑ j, |H x j|^Q) ≤ T}

theorem momentSublevel_convex {E : Type*} [AddCommGroup E] [Module ℝ E]
    {M : ℕ} (H : E →ₗ[ℝ] (Fin M → ℝ)) (Q T : ℝ)
    (hQ : 1 ≤ Q) : Convex ℝ (momentSublevel H Q T) := by
  intro x hx y hy a b ha hb hab
  change (∑ j, |H x j|^Q) ≤ T at hx
  change (∑ j, |H y j|^Q) ≤ T at hy
  change (∑ j, |H (a • x+b • y) j|^Q) ≤ T
  calc
    _ = ∑ j : Fin M, |a*H x j+b*H y j|^Q := by
      simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    _ ≤ ∑ j : Fin M, (a*|H x j|^Q+b*|H y j|^Q) :=
      Finset.sum_le_sum (fun j _ => abs_rpow_convex_step Q (H x j) (H y j)
        a b hQ ha hb hab)
    _ = a*(∑ j : Fin M, |H x j|^Q)+b*(∑ j : Fin M, |H y j|^Q) := by
      rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ a*T+b*T := add_le_add
      (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
    _ = T := by rw [← add_mul, hab, one_mul]

theorem momentSublevel_zero {E : Type*} [AddCommGroup E] [Module ℝ E]
    {M : ℕ} (H : E →ₗ[ℝ] (Fin M → ℝ)) (Q T : ℝ)
    (hQ : 0 < Q) (hT : 0 ≤ T) : (0 : E) ∈ momentSublevel H Q T := by
  simpa [momentSublevel, Real.zero_rpow (ne_of_gt hQ)] using hT

/-- Apply the inactive-ball theorem to the actual convex moment
sublevel. The remaining input is the metric minimizing property
of the individual projection. -/
theorem interlace_moment_projection
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {M : ℕ} (H : E →ₗ[ℝ] (Fin M → ℝ)) (Q R L : ℝ) (a v : E)
    (hQ : 1 ≤ Q) (hR : 0 ≤ R) (hL : 2 ≤ L) (ha : ‖a‖ ≤ 1)
    (hv : v ∈ momentSublevel H Q ((L*R)^Q) ∩ Metric.closedBall (0 : E) L)
    (hm : ‖a-v‖ = ⨅ w : ↥(momentSublevel H Q ((L*R)^Q) ∩
      Metric.closedBall (0 : E) L), ‖a-(w : E)‖) :
    ‖v‖ ≤ 1 ∧ ‖v‖ < L ∧
      ‖a-v‖ = ⨅ w : momentSublevel H Q ((L*R)^Q), ‖a-(w : E)‖ := by
  have hT : 0 ≤ (L*R)^Q := Real.rpow_nonneg
    (mul_nonneg (by linarith) hR) Q
  exact interlace_ball_inactive (momentSublevel H Q ((L*R)^Q)) a v L
    (momentSublevel_convex H Q _ hQ)
    (momentSublevel_zero H Q _ (by linarith) hT) ha hL hv hm

#print axioms abs_rpow_convex_step
#print axioms momentSublevel_convex
#print axioms momentSublevel_zero
#print axioms interlace_moment_projection

end PTInterlace

