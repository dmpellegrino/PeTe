import LPChunks.Main11B
open scoped BigOperators


namespace PTInterlace
open scoped BigOperators

/-- Row weighting of a fixed family of linear forms. -/
noncomputable def rowWeightedMap {E : Type*} [AddCommGroup E] [Module ℝ E]
    {M : ℕ} (H : E →ₗ[ℝ] (Fin M → ℝ)) (theta : Fin M → ℝ) :
    E →ₗ[ℝ] (Fin M → ℝ) where
  toFun x j := theta j*H x j
  map_add' x y := by
    ext j
    change theta j*H (x+y) j = theta j*H x j+theta j*H y j
    simp only [map_add, Pi.add_apply, mul_add]
  map_smul' c x := by
    ext j
    change theta j*H (c • x) j =
      (RingHom.id ℝ c) • (theta j*H x j)
    simp only [RingHom.id_apply, map_smul, Pi.smul_apply, smul_eq_mul]
    ring

/-- Direct stability estimate for the actual coordinate-decreased
moment sublevel. No compactness of the family of projections is used. -/
theorem moment_projection_coordinate_stability
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {M : ℕ} (H : E →ₗ[ℝ] (Fin M → ℝ)) (theta : Fin M → ℝ)
    (j : Fin M) (u Q T : ℝ) (a v w : E)
    (hth : ∀ k, 0 ≤ theta k) (hj : 0 < theta j)
    (hu : 0 ≤ u) (hu' : u ≤ theta j) (hQ : 1 ≤ Q)
    (hT : 0 ≤ T) (ha : ‖a‖ ≤ 1)
    (hv : v ∈ momentSublevel (rowWeightedMap H theta) Q T)
    (hw : w ∈ momentSublevel (rowWeightedMap H (Function.update theta j u)) Q T)
    (hmv : ‖a-v‖ = ⨅ x : momentSublevel (rowWeightedMap H theta) Q T, ‖a-(x:E)‖)
    (hmw : ‖a-w‖ = ⨅ x : momentSublevel (rowWeightedMap H (Function.update theta j u)) Q T,
      ‖a-(x:E)‖) :
    ‖v-w‖^2 ≤ 4*(1-u/theta j) := by
  let phi := Function.update theta j u
  let t := u/theta j
  let C := momentSublevel (rowWeightedMap H theta) Q T
  let D := momentSublevel (rowWeightedMap H phi) Q T
  have hQ0 : 0 < Q := by linarith
  have hc : Convex ℝ C := momentSublevel_convex _ Q T hQ
  have hd : Convex ℝ D := momentSublevel_convex _ Q T hQ
  have hzC : (0:E) ∈ C := momentSublevel_zero _ Q T hQ0 hT
  have hzD : (0:E) ∈ D := momentSublevel_zero _ Q T hQ0 hT
  have hv1 := (projection_norm_le_target C a v hc hv hmv hzC).trans ha
  have hw1 := (projection_norm_le_target D a w hd hw hmw hzD).trans ha
  obtain ⟨ht0,ht1,h1,h2⟩ := coordinate_decrease_cross_weights theta j u hth hj hu hu'
  have htw : t • w ∈ C := by
    change (∑ k : Fin M, |theta k*H (t • w) k|^Q) ≤ T
    exact (weighted_moment_contraction H phi theta Q t w hQ0.le ht0 h2).trans hw
  have htv : t • v ∈ D := by
    change (∑ k : Fin M, |phi k*H (t • v) k|^Q) ≤ T
    exact (weighted_moment_contraction H theta phi Q t v hQ0.le ht0 h1).trans hv
  exact projection_cross_contraction_bound C D a v w t hc hd hv hw hmv hmw
    ha hv1 hw1 ht1 htw htv

#print axioms moment_projection_coordinate_stability

end PTInterlace

