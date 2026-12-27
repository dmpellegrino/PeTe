import LPChunks.Main11A
open scoped BigOperators


namespace PTInterlace
open scoped BigOperators Topology

/-- Quantitative stability from cross-feasible contractions. In the
normalized case the two projections and the target have norm at most
one. If t times each projection is admissible for the other problem,
their squared distance is bounded by 4(1-t). -/
theorem projection_cross_contraction_bound
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (C D : Set E) (a v w : E) (t : ℝ)
    (hc : Convex ℝ C) (hd : Convex ℝ D)
    (hv : v ∈ C) (hw : w ∈ D)
    (hmv : ‖a-v‖ = ⨅ x : C, ‖a-(x : E)‖)
    (hmw : ‖a-w‖ = ⨅ x : D, ‖a-(x : E)‖)
    (ha : ‖a‖ ≤ 1) (hv1 : ‖v‖ ≤ 1) (hw1 : ‖w‖ ≤ 1)
    (ht : t ≤ 1) (htw : t • w ∈ C) (htv : t • v ∈ D) :
    ‖v-w‖^2 ≤ 4*(1-t) := by
  have h1 := (norm_eq_iInf_iff_real_inner_le_zero hc hv).1 hmv (t • w) htw
  have h2 := (norm_eq_iInf_iff_real_inner_le_zero hd hw).1 hmw (t • v) htv
  rw [inner_sub_right, real_inner_smul_right] at h1 h2
  have he : ‖v-w‖^2 =
      @inner ℝ E _ (a-v) w - @inner ℝ E _ (a-v) v +
      (@inner ℝ E _ (a-w) v - @inner ℝ E _ (a-w) w) := by
    rw [← real_inner_self_eq_norm_sq (v-w)]
    simp only [inner_sub_left, inner_sub_right]
    ring
  have hresv : ‖a-v‖ ≤ 2 := by
    have h := norm_sub_le a v
    linarith only [h,ha,hv1]
  have hresw : ‖a-w‖ ≤ 2 := by
    have h := norm_sub_le a w
    linarith only [h,ha,hw1]
  have hA : @inner ℝ E _ (a-v) w ≤ 2 := by
    calc
      _ ≤ ‖a-v‖*‖w‖ := real_inner_le_norm _ _
      _ ≤ 2*1 := mul_le_mul hresv hw1 (norm_nonneg _) (by norm_num)
      _ = 2 := by ring
  have hB : @inner ℝ E _ (a-w) v ≤ 2 := by
    calc
      _ ≤ ‖a-w‖*‖v‖ := real_inner_le_norm _ _
      _ ≤ 2*1 := mul_le_mul hresw hv1 (norm_nonneg _) (by norm_num)
      _ = 2 := by ring
  have hsum : @inner ℝ E _ (a-v) w + @inner ℝ E _ (a-w) v ≤ 4 := by
    linarith only [hA,hB]
  have hprod := mul_le_mul_of_nonneg_left hsum (sub_nonneg.mpr ht)
  nlinarith only [h1,h2,he,hprod]

/-- A pointwise moment inequality is preserved under contracting the
argument while changing row weights, provided the effective absolute
weights are no larger than before. -/
theorem weighted_moment_contraction {E : Type*} [AddCommGroup E] [Module ℝ E]
    {M : ℕ} (H : E →ₗ[ℝ] (Fin M → ℝ)) (theta phi : Fin M → ℝ)
    (Q t : ℝ) (x : E) (hQ : 0 ≤ Q) (ht : 0 ≤ t)
    (hweight : ∀ j, t*|phi j| ≤ |theta j|) :
    (∑ j : Fin M, |phi j*H (t • x) j|^Q) ≤
      ∑ j : Fin M, |theta j*H x j|^Q := by
  apply Finset.sum_le_sum
  intro j _
  apply Real.rpow_le_rpow (abs_nonneg _) _ hQ
  simp only [map_smul, Pi.smul_apply, RingHom.id_apply, smul_eq_mul, abs_mul,
    abs_of_nonneg ht]
  calc
    |phi j| * (t * |H x j|) = (t * |phi j|) * |H x j| := by ring
    _ ≤ |theta j| * |H x j| :=
      mul_le_mul_of_nonneg_right (hweight j) (abs_nonneg _)

/-- For decreasing one positive coordinate of theta to u, the ratio
u/theta_j contracts each of the two weighted moment bodies into the
other. This is enough for inward differentiation in the manuscript. -/
theorem coordinate_decrease_cross_weights {M : ℕ}
    (theta : Fin M → ℝ) (j : Fin M) (u : ℝ)
    (hth : ∀ k, 0 ≤ theta k) (hj : 0 < theta j)
    (hu : 0 ≤ u) (hu' : u ≤ theta j) :
    let phi := Function.update theta j u
    let t := u/theta j
    0 ≤ t ∧ t ≤ 1 ∧
      (∀ k, t*|phi k| ≤ |theta k|) ∧
      (∀ k, t*|theta k| ≤ |phi k|) := by
  dsimp only
  have ht : 0 ≤ u/theta j := div_nonneg hu hj.le
  have ht1 : u/theta j ≤ 1 := (div_le_one hj).2 hu'
  refine ⟨ht,ht1,?_,?_⟩
  · intro k
    by_cases hk : k = j
    · subst k
      rw [Function.update_self, abs_of_nonneg hu, abs_of_nonneg hj.le]
      calc
        u/theta j*u ≤ 1*u := mul_le_mul_of_nonneg_right ht1 hu
        _ ≤ theta j := by simpa using hu'
    · rw [Function.update_of_ne hk]
      rw [abs_of_nonneg (hth k)]
      simpa using mul_le_mul_of_nonneg_right ht1 (hth k)
  · intro k
    by_cases hk : k = j
    · subst k
      rw [Function.update_self, abs_of_nonneg hu, abs_of_nonneg hj.le,
        div_mul_cancel₀ _ (ne_of_gt hj)]
    · rw [Function.update_of_ne hk]
      simpa using mul_le_mul_of_nonneg_right ht1 (abs_nonneg (theta k))

/-- Quantitative squared-distance stability implies convergence of
the projected vectors as the contraction factor tends to one. -/
theorem projection_tendsto_of_contraction
    {E A : Type*} [NormedAddCommGroup E]
    (l : Filter A) (v : E) (V : A → E) (t : A → ℝ)
    (ht : Filter.Tendsto t l (𝓝 1))
    (h : ∀ᶠ i in l, ‖V i-v‖^2 ≤ 4*(1-t i)) :
    Filter.Tendsto V l (𝓝 v) := by
  apply Metric.tendsto_nhds.2
  intro eps heps
  have hlim : Filter.Tendsto (fun i => 4*(1-t i)) l (𝓝 (0 : ℝ)) := by
    have hh : Filter.Tendsto (fun i : A => (1 : ℝ)-t i) l (𝓝 ((1 : ℝ)-1)) :=
      tendsto_const_nhds.sub ht
    simpa only [sub_self, mul_zero] using (tendsto_const_nhds.mul hh :
      Filter.Tendsto (fun i : A => (4 : ℝ)*(1-t i)) l (𝓝 ((4 : ℝ)*(1-1))))
  have he : ∀ᶠ i in l, 4*(1-t i) < eps^2 := by
    exact hlim (IsOpen.mem_nhds isOpen_Iio (by positivity : (0 : ℝ) < eps^2))
  filter_upwards [h,he] with i hi hj
  rw [dist_eq_norm]
  apply lt_of_not_ge
  intro hn
  have hp := mul_nonneg (sub_nonneg.mpr hn)
    (show 0 ≤ ‖V i-v‖+eps by positivity)
  nlinarith only [hi,hj,hp]

#print axioms projection_cross_contraction_bound
#print axioms weighted_moment_contraction
#print axioms coordinate_decrease_cross_weights
#print axioms projection_tendsto_of_contraction

end PTInterlace

