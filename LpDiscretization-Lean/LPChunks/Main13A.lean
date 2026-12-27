import LPChunks.Main12
open scoped BigOperators


namespace PTInterlace
open scoped BigOperators Topology

/-- A single-coordinate change of the moment constraint factors exactly
into a scalar power difference and the fixed row evaluated at x. -/
theorem moment_coordinate_difference
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    {M : ℕ} (H : E →ₗ[ℝ] (Fin M → ℝ)) (theta : Fin M → ℝ)
    (j : Fin M) (u Q T : ℝ) (x : E)
    (hj : 0 ≤ theta j) (hu : 0 ≤ u) :
    momentConstraint (rowWeightedMap H theta) Q T x -
      momentConstraint (rowWeightedMap H (Function.update theta j u)) Q T x =
      (theta j^Q-u^Q)*|H x j|^Q/Q := by
  classical
  unfold momentConstraint
  change ((∑ k : Fin M, |theta k*H x k|^Q)-T)/Q -
      ((∑ k : Fin M, |Function.update theta j u k*H x k|^Q)-T)/Q = _
  rw [← sub_div]
  have hs : (∑ k : Fin M, |theta k*H x k|^Q) -
      (∑ k : Fin M, |Function.update theta j u k*H x k|^Q) =
      |theta j*H x j|^Q-|u*H x j|^Q := by
    rw [← Finset.sum_sub_distrib]
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hk
      simp [Function.update_of_ne hk]
    · simp
  rw [show (∑ k : Fin M, |theta k*H x k|^Q)-T -
      ((∑ k : Fin M, |Function.update theta j u k*H x k|^Q)-T) =
      (∑ k : Fin M, |theta k*H x k|^Q) -
      (∑ k : Fin M, |Function.update theta j u k*H x k|^Q) by ring, hs]
  rw [abs_mul, abs_mul, abs_of_nonneg hj, abs_of_nonneg hu,
    Real.mul_rpow hj (abs_nonneg _), Real.mul_rpow hu (abs_nonneg _)]
  ring

/-- The inward difference quotient of the scalar weight power,
normalized by Q, tends to theta^(Q-1). The parameter is the signed
increment, so this is precisely the left derivative at a positive
coordinate of the balancing cube. -/
theorem weight_power_left_quotient (theta Q : ℝ)
    (htheta : 0 < theta) (hQ : 2 ≤ Q) :
    Filter.Tendsto
      (fun t : ℝ => ((theta+t)^Q-theta^Q)/t/Q)
      (𝓝[Set.Iio (0 : ℝ)] 0) (𝓝 (theta^(Q-1))) := by
  have hd : HasDerivAt (fun x : ℝ => x^Q) (Q*theta^(Q-1)) theta :=
    Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt htheta))
  have h := hd.tendsto_slope_zero_left
  have h' : Filter.Tendsto (fun t : ℝ => ((theta+t)^Q-theta^Q)/t)
      (𝓝[Set.Iio (0 : ℝ)] 0) (𝓝 (Q*theta^(Q-1))) := by
    simpa only [smul_eq_mul, div_eq_mul_inv, mul_comm] using h
  have hh := h'.div_const Q
  have hQne : Q ≠ 0 := by linarith
  have hcancel : Q*theta^(Q-1)/Q = theta^(Q-1) := by
    rw [mul_comm Q, mul_div_cancel_right₀ _ hQne]
  rw [hcancel] at hh
  exact hh

/-- One-sided optimality from the saddle upper estimate.  This avoids
having to first prove a two-sided derivative of the moving value
function: the fixed original projection is enough for the required
column estimate. -/
theorem inward_saddle_column_limit
    {A I : Type*} [Fintype I] (l : Filter A) [l.NeBot]
    (q : I → A → ℝ) (d : I → ℝ)
    (improvement : A → ℝ) (B : ℝ)
    (hlim : ∀ i, Filter.Tendsto (q i) l (𝓝 (d i)))
    (hbelow : ∀ᶠ t in l, (∑ i, q i t) ≤ improvement t)
    (habove : ∀ᶠ t in l, improvement t ≤ B) :
    (∑ i, d i) ≤ B := by
  have hs : Filter.Tendsto (fun t => ∑ i, q i t) l (𝓝 (∑ i, d i)) := by
    exact tendsto_finset_sum _ (fun i _ => hlim i)
  have h : ∀ᶠ t in l, (∑ i, q i t) ≤ B :=
    (hbelow.and habove).mono (fun _ ht => ht.1.trans ht.2)
  exact le_of_tendsto hs h

/-- Extract a single level of the column estimate from the summed
inward optimality bound, keeping the zero-weight case explicit. -/
theorem balance_column_from_inward_bound {M N : ℕ}
    (theta D : ℝ) (f : Fin M → Fin N → ℝ)
    (hth1 : theta ≤ 1)
    (hf : ∀ i m, 0 ≤ f i m)
    (hs : (∑ m, ∑ i, f i m) ≤ D) (m : Fin N) :
    theta*(∑ i, f i m) ≤ D := by
  have hsum : (∑ i, f i m) ≤ ∑ k, ∑ i, f i k :=
    Finset.single_le_sum (fun k _ => Finset.sum_nonneg (fun i _ => hf i k))
      (Finset.mem_univ m)
  have hn : 0 ≤ ∑ i, f i m := Finset.sum_nonneg (fun i _ => hf i m)
  calc
    _ ≤ 1*(∑ i, f i m) := mul_le_mul_of_nonneg_right hth1 hn
    _ = _ := one_mul _
    _ ≤ D := hsum.trans hs

#print axioms moment_coordinate_difference
#print axioms weight_power_left_quotient
#print axioms inward_saddle_column_limit
#print axioms balance_column_from_inward_bound

end PTInterlace

