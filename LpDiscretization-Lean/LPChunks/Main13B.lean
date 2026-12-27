import LPChunks.Main13A
open scoped BigOperators


namespace PTInterlace
open scoped BigOperators Topology

/-- At a minimum of the balancing objective, decreasing one coordinate
by a positive amount s gives an upper bound on total improvement.
Here c is the common normalization of the half-squared distances. -/
theorem balance_inward_improvement {I : Type*} [Fintype I]
    (V W : I → ℝ) (c D s : ℝ) (hc : 0 < c) (hs : 0 < s)
    (hmin : c*(∑ i, V i) ≤ c*(∑ i, W i)+D*s) :
    (∑ i, (V i-W i)/s) ≤ D/c := by
  rw [← Finset.sum_div, Finset.sum_sub_distrib]
  apply (div_le_iff₀ hs).2
  calc
    (∑ i, V i) - (∑ i, W i) ≤ (D*s)/c := by
      apply (le_div_iff₀ hc).2
      calc
        ((∑ i, V i) - (∑ i, W i))*c =
            c*(∑ i, V i) - c*(∑ i, W i) := by ring
        _ ≤ D*s := (sub_le_iff_le_add).2 (by simpa only [add_comm] using hmin)
    _ = (D/c)*s := by ring

/-- For a decrease from theta_j to u, the concrete upper saddle
inequality supplies the lower bound on improvement needed for the
column estimate. The moving multiplier is evaluated at the new
projection, but the moment coefficient is evaluated at the old one. -/
theorem moment_inward_improvement
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {M : ℕ} (H : E →ₗ[ℝ] (Fin M → ℝ)) (theta : Fin M → ℝ)
    (j : Fin M) (u Q T lam mu : ℝ) (a v w : E)
    (hQ : 2 ≤ Q) (hu : 0 ≤ u) (hu' : u < theta j)
    (hl : 0 ≤ lam) (hm : 0 ≤ mu)
    (hv : v ∈ momentSublevel (rowWeightedMap H theta) Q T)
    (hw : w ∈ momentSublevel (rowWeightedMap H (Function.update theta j u)) Q T)
    (hn : innerₗ E (a-v) = lam • momentGradient (rowWeightedMap H theta) Q v)
    (hn' : innerₗ E (a-w) = mu • momentGradient (rowWeightedMap H (Function.update theta j u)) Q w)
    (hi : (∑ k : Fin M, |rowWeightedMap H theta v k|^Q) < T → lam = 0)
    (hi' : (∑ k : Fin M, |rowWeightedMap H (Function.update theta j u) w k|^Q) < T → mu = 0) :
    mu*((theta j^Q-u^Q)/(theta j-u)/Q)*|H v j|^Q ≤
      (‖a-v‖^2/2-‖a-w‖^2/2)/(theta j-u) := by
  have hs : 0 < theta j-u := sub_pos.mpr hu'
  have hth : 0 ≤ theta j := hu.trans hu'.le
  have h := (moment_value_sandwich (rowWeightedMap H theta)
    (rowWeightedMap H (Function.update theta j u)) Q T lam mu a v w
    hQ hl hm hv hw hn hn' hi hi').2
  have he := moment_coordinate_difference H theta j u Q T v hth hu
  have hneg : mu*(momentConstraint (rowWeightedMap H theta) Q T v -
      momentConstraint (rowWeightedMap H (Function.update theta j u)) Q T v) ≤
      ‖a-v‖^2/2-‖a-w‖^2/2 := by
    nlinarith only [h]
  rw [he] at hneg
  have hdiv := div_le_div_of_nonneg_right hneg hs.le
  have heq : mu*((theta j^Q-u^Q)/(theta j-u)/Q)*|H v j|^Q =
      (mu*((theta j^Q-u^Q)*|H v j|^Q/Q))/(theta j-u) := by ring
  rw [heq]
  exact hdiv

/-- Limit of the concrete coefficient in the inward inequality:
only the convergence of the moving multiplier is needed because
the row evaluation is fixed. -/
theorem moment_inward_coefficient_tendsto
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    {M : ℕ} (H : E →ₗ[ℝ] (Fin M → ℝ)) (v : E)
    (j : Fin M) (theta Q lam : ℝ) (mu : ℝ → ℝ)
    (htheta : 0 < theta) (hQ : 2 ≤ Q)
    (hmu : Filter.Tendsto mu (𝓝[Set.Iio (0 : ℝ)] 0) (𝓝 lam)) :
    Filter.Tendsto
      (fun t : ℝ => mu t*(((theta+t)^Q-theta^Q)/t/Q)*|H v j|^Q)
      (𝓝[Set.Iio (0 : ℝ)] 0)
      (𝓝 (lam*theta^(Q-1)*|H v j|^Q)) :=
  (hmu.mul (weight_power_left_quotient theta Q htheta hQ)).mul_const _

/-- The column estimate after passing to the limit, including its exact
factor theta_j. The case theta_j=0 follows independently from the
vanishing of the weighted row. -/
theorem balance_column_weighted {M N : ℕ}
    (theta B : ℝ) (Q : Fin N → ℝ)
    (lam z : Fin M → Fin N → ℝ)
    (htheta : 0 ≤ theta) (htheta1 : theta ≤ 1)
    (hQ : ∀ m, 2 ≤ Q m) (hlam : ∀ i m, 0 ≤ lam i m)
    (hs : (∑ m, ∑ i, lam i m*theta^(Q m-1)*|z i m|^(Q m)) ≤ B)
    (m : Fin N) :
    (∑ i, lam i m*|theta*z i m|^(Q m)) ≤ B := by
  have hterm : ∀ i k, 0 ≤ lam i k*theta^(Q k-1)*|z i k|^(Q k) :=
    fun i k => mul_nonneg (mul_nonneg (hlam i k) (Real.rpow_nonneg htheta _))
      (Real.rpow_nonneg (abs_nonneg _) _)
  have h := balance_column_from_inward_bound theta B
    (fun i k => lam i k*theta^(Q k-1)*|z i k|^(Q k)) htheta1 hterm hs m
  have he : (∑ i, lam i m*|theta*z i m|^(Q m)) =
      theta*(∑ i, lam i m*theta^(Q m-1)*|z i m|^(Q m)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [abs_mul, abs_of_nonneg htheta, Real.mul_rpow htheta (abs_nonneg _)]
    have ht : theta^(Q m) = theta*theta^(Q m-1) := by
      have hqm : 0 ≤ Q m-1 := by linarith [hQ m]
      calc
        theta^(Q m) = theta^((1 : ℝ)+(Q m-1)) := by congr 1; ring
        _ = theta^(1 : ℝ)*theta^(Q m-1) :=
          Real.rpow_add_of_nonneg htheta zero_le_one hqm
        _ = _ := by rw [Real.rpow_one]
    rw [ht]
    ring
  rw [he]
  exact h

#print axioms balance_inward_improvement
#print axioms moment_inward_improvement
#print axioms moment_inward_coefficient_tendsto
#print axioms balance_column_weighted

end PTInterlace

