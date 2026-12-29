import Tail74
namespace TypicalBH
open MeasureTheory Real Radial Filter Topology

theorem tightD {n : ℕ} [NeZero n] (_hn : 2 ≤ n)
    (hl : ∀ v ε : ℝ, 0 < v → 0 < ε → ∀ᶠ m : ℕ in atTop,
      (uniformSphere (volume : Measure (VecD m n))).real {a | sphereRatioD a ≤ v} ≤
        ε + 4*(4:ℝ)^n*v^2) {ε : ℝ} (he : 0 < ε) :
    ∃ u v : ℝ, 0 < u ∧ u < v ∧ ∀ᶠ m : ℕ in atTop,
      1-ε ≤ (uniformSphere (volume : Measure (VecD m n))).real
        {a | u ≤ sphereRatioD a ∧ sphereRatioD a ≤ v} := by
  obtain ⟨v,hv,ht⟩ := upperTightD n (half_pos he)
  let u := min (1/2 : ℝ) (ε/4/(4*4^n))
  have hu : 0 < u := by unfold u; positivity
  have hu1 : u ≤ 1/2 := min_le_left _ _
  have hsmall : 4*(4:ℝ)^n*u^2 ≤ ε/4 := by
    have h1 := (le_div_iff₀ (by positivity : 0 < 4*(4:ℝ)^n)).mp
      (show u ≤ ε/4/(4*4^n) from min_le_right _ _)
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right (by nlinarith : u^2 ≤ u) (by positivity)).trans h1
  refine ⟨u,v,hu,by linarith,?_⟩
  filter_upwards [hl u (ε/4) hu (by positivity), ht] with m hlo hhi
  unfold tailD at hhi
  rw [← gaussian_direction] at hlo hhi ⊢
  let μ := (gaussian (VecD m n)).map direction
  have hprob : IsProbabilityMeasure μ := ⟨by unfold μ; rw [Measure.map_apply measurable_direction MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  let A := {a : S (VecD m n) | sphereRatioD a ≤ u}
  let B := {a : S (VecD m n) | v < sphereRatioD a}
  let E := {a : S (VecD m n) | u ≤ sphereRatioD a ∧ sphereRatioD a ≤ v}
  have hu' : (A ∪ B) ∪ E = Set.univ := by
    apply Set.eq_univ_of_forall
    intro a
    rcases le_total (sphereRatioD a) u with h | h
    · exact Or.inl (Or.inl h)
    rcases lt_or_ge v (sphereRatioD a) with k | k
    · exact Or.inl (Or.inr k)
    exact Or.inr ⟨h,k⟩
  have h := measureReal_union_le (μ := μ) (A ∪ B) E
  rw [hu', probReal_univ] at h
  change μ.real A ≤ _ at hlo
  change μ.real B ≤ _ at hhi
  change 1-ε ≤ μ.real E
  linarith only [h, measureReal_union_le (μ := μ) A B, hlo, hhi, hsmall]

#print axioms tightD
end TypicalBH
