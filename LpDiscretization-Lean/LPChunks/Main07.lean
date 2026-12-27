import LPChunks.Main07A
open scoped BigOperators


namespace PTInterlace

/-- A minimizing projection onto a convex set containing zero has norm
at most the norm of the original vector. The proof uses the supporting
inequality and the exact Hilbert-space norm identity. -/
theorem projection_norm_le_target
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (C : Set E) (a v : E) (hc : Convex ℝ C) (hv : v ∈ C)
    (hm : ‖a-v‖ = ⨅ w : C, ‖a-(w : E)‖)
    (hzero : (0 : E) ∈ C) : ‖v‖ ≤ ‖a‖ := by
  have hs := projection_support_nonneg C a v hc hv hm hzero
  have he : ‖a‖^2 =
      ‖a-v‖^2 + 2 * (@inner ℝ E _ (a-v) v) + ‖v‖^2 := by
    calc
      ‖a‖^2 = ‖(a-v)+v‖^2 := by rw [sub_add_cancel]
      _ = _ := norm_add_sq_real _ _
  have hsq : ‖v‖^2 ≤ ‖a‖^2 := by
    linarith only [he, hs, sq_nonneg ‖a-v‖]
  by_contra! h
  have hp : 0 < (‖v‖ - ‖a‖) * (‖v‖ + ‖a‖) :=
    mul_pos (sub_pos.mpr h) (by linarith [norm_nonneg a])
  nlinarith only [hp, hsq]

/-- An interior minimizing point for a convex set intersected with a
ball also minimizes over the full convex set. No multiplier theorem
or differentiability assumption is needed. -/
theorem projection_remove_inactive_ball
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (C : Set E) (a v : E) (L : ℝ)
    (hc : Convex ℝ C) (hv : v ∈ C)
    (hinterior : ‖v‖ < L)
    (hmin : ‖a-v‖ = ⨅ w : ↥(C ∩ Metric.closedBall (0 : E) L),
      ‖a-(w : E)‖) :
    ‖a-v‖ = ⨅ w : C, ‖a-(w : E)‖ := by
  have hball : Convex ℝ (Metric.closedBall (0 : E) L) :=
    convex_closedBall (0 : E) L
  have hvc : v ∈ C ∩ Metric.closedBall (0 : E) L :=
    ⟨hv, by simpa [Metric.mem_closedBall, dist_zero_right] using hinterior.le⟩
  have hs := (norm_eq_iInf_iff_real_inner_le_zero (hc.inter hball) hvc).1 hmin
  apply (norm_eq_iInf_iff_real_inner_le_zero hc hv).2
  intro w hw
  let D := L - ‖v‖
  let t := D / (D + ‖w-v‖ + 1)
  have hD : 0 < D := sub_pos.mpr hinterior
  have hden : 0 < D + ‖w-v‖ + 1 := by linarith [norm_nonneg (w-v)]
  have ht : 0 < t := div_pos hD hden
  have ht1 : t ≤ 1 := by
    apply (div_le_iff₀ hden).2
    linarith [norm_nonneg (w-v)]
  have hts : t * ‖w-v‖ ≤ D := by
    dsimp [t]
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ hden).2
    have hp := mul_nonneg hD.le (show 0 ≤ D+1 by linarith)
    nlinarith only [hp]
  let x := (1-t) • v + t • w
  have hxC : x ∈ C := hc hv hw (sub_nonneg.mpr ht1) ht.le (by ring)
  have hx : x = v + t • (w-v) := by
    dsimp [x]
    rw [sub_smul, one_smul, smul_sub]
    abel
  have hxnorm : ‖x‖ ≤ L := by
    rw [hx]
    calc
      ‖v + t • (w-v)‖ ≤ ‖v‖ + ‖t • (w-v)‖ := norm_add_le _ _
      _ = ‖v‖ + t * ‖w-v‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht]
      _ ≤ L := by dsimp [D] at hts; linarith only [hts]
  have hxball : x ∈ Metric.closedBall (0 : E) L := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hxnorm
  have hh := hs x ⟨hxC, hxball⟩
  have hsub : x-v = t • (w-v) := by rw [hx]; abel
  rw [hsub, real_inner_smul_right] at hh
  by_contra! hpos
  exact (not_lt_of_ge hh) (mul_pos ht hpos)

/-- In the normalized interlaced-projections argument the rows have
norm at most one and the dilation radii are at least two. Hence every
constrained minimizing projection lies strictly inside its ball. -/
theorem interlace_ball_inactive
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (C : Set E) (a v : E) (L : ℝ)
    (hc : Convex ℝ C) (hzero : (0 : E) ∈ C)
    (ha : ‖a‖ ≤ 1) (hL : 2 ≤ L)
    (hv : v ∈ C ∩ Metric.closedBall (0 : E) L)
    (hm : ‖a-v‖ = ⨅ w : ↥(C ∩ Metric.closedBall (0 : E) L),
      ‖a-(w : E)‖) :
    ‖v‖ ≤ 1 ∧ ‖v‖ < L ∧
      ‖a-v‖ = ⨅ w : C, ‖a-(w : E)‖ := by
  have hball : Convex ℝ (Metric.closedBall (0 : E) L) :=
    convex_closedBall (0 : E) L
  have hz : (0 : E) ∈ C ∩ Metric.closedBall (0 : E) L :=
    ⟨hzero, by simpa [Metric.mem_closedBall] using (show 0 ≤ L by linarith)⟩
  have hnorm := (projection_norm_le_target
    (C ∩ Metric.closedBall (0 : E) L) a v (hc.inter hball) hv hm hz).trans ha
  have hlt : ‖v‖ < L := by linarith only [hnorm, hL]
  exact ⟨hnorm, hlt, projection_remove_inactive_ball C a v L hc hv.1 hlt hm⟩

#print axioms projection_norm_le_target
#print axioms projection_remove_inactive_ball
#print axioms interlace_ball_inactive

end PTInterlace

