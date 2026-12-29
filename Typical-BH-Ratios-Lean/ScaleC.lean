import Ratios
namespace TypicalBH
open MeasureTheory Real Filter Topology Torus Radial
noncomputable section

def scaledLimit {d : ℕ → ℕ} (S : ∀ m, Finset (Fin (d m) → ℕ)) (a : ℕ → ℝ) (c : ℝ) :=
  ∀ ε : ℝ, 0 < ε → Tendsto (fun m =>
    (uniformSphere (volume : Measure (Coeff (S m)))).real
      {x | ε < |a m * sphereRatio m x - c|}) atTop (𝓝 0)

theorem changeScale {d : ℕ → ℕ} {S : ∀ m, Finset (Fin (d m) → ℕ)}
    [∀ m, Nonempty ↥(S m)]
    {a b k : ℕ → ℝ} {c : ℝ} (ha : scaledLimit S a 1)
    (hk : Tendsto k atTop (𝓝 c)) (he : ∀ᶠ m in atTop, b m = k m * a m) :
    scaledLimit S b c := by
  intro ε hε
  let D := |c| + 1
  have hd : 0 < D := by unfold D; positivity
  have hu := (tendsto_order.1 hk.abs).2 D (by unfold D; linarith)
  have hv := (Metric.tendsto_nhds.mp hk) (ε/2) (by positivity)
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_
    (ha (ε/2/D) (by positivity))
  filter_upwards [he,hu,hv] with m hm h1 h2
  rw [Real.dist_eq] at h2
  have : IsProbabilityMeasure (uniformSphere (volume : Measure (Coeff (S m)))) := by
    rw [← gaussian_direction]
    exact Measure.isProbabilityMeasure_map measurable_direction.aemeasurable
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro x hx
  change ε < |b m * sphereRatio m x - c| at hx
  change ε/2/D < |a m * sphereRatio m x - 1|
  by_contra! h
  rw [hm, show k m * a m * sphereRatio m x - c =
      k m * (a m * sphereRatio m x - 1) + (k m - c) by ring] at hx
  have h3 := abs_add_le (k m * (a m * sphereRatio m x - 1)) (k m - c)
  rw [abs_mul] at h3
  have h4 := mul_le_mul h1.le h (abs_nonneg _) hd.le
  rw [mul_div_cancel₀ _ hd.ne'] at h4
  linarith
theorem scaleByRoot {d : ℕ → ℕ} {S : ∀ m, Finset (Fin (d m) → ℕ)}
    [∀ m, Nonempty ↥(S m)] {r H L : ℕ → ℝ} {u v : ℝ}
    (ha : scaledLimit S (fun m => √(H m) / r m) 1)
    (hr : Tendsto r atTop (𝓝 u)) (hh : Tendsto (fun m => H m / L m) atTop (𝓝 v))
    (hu : 0 < u) (hv : 0 < v) (hl : ∀ᶠ m in atTop, 0 < L m) :
    scaledLimit S (fun m => √(L m)) (u / √v) := by
  apply changeScale ha (hr.div hh.sqrt (by positivity))
  filter_upwards [hl,hr.eventually (lt_mem_nhds hu),hh.eventually (lt_mem_nhds hv)] with m h r1 h1
  change 0 < r m at r1
  change 0 < H m / L m at h1
  have hp := (div_pos_iff_of_pos_right h).mp h1
  change √(L m) = r m / √(H m / L m) * (√(H m) / r m)
  rw [Real.sqrt_div hp.le]
  field_simp
#print axioms changeScale
#print axioms scaleByRoot
end
end TypicalBH

