import ComponentBlocks
import FluxRestriction
noncomputable section
namespace Helson
open MeasureTheory Set Filter Topology Metric
open scoped Real
variable {K : Set ℂ}

theorem blocks_neighborhood (hk : IsCompact K) (s : Finset (Set ℂ))
    (hb : ∀ B ∈ s, Block K B) {U : Set ℂ} (ho : IsOpen U) (hu : (⋃ B ∈ s, B) ⊆ U) :
    ∃ F : Set ℂ, IsCompact F ∧ IsClosed (K \ F) ∧ F ⊆ K ∧
      (⋃ B ∈ s, B) ⊆ F ∧ F ⊆ U := by
  classical
  letI := isCompact_iff_compactSpace.mp hk
  have H (B) (h : B ∈ s) := block_separate hk (hb B h) ho
    ((subset_iUnion₂_of_subset B h (Subset.refl B)).trans hu)
  choose! W cw sw tw using H
  let V := ⋃ B ∈ s, W B
  have cv : IsClopen V := isClopen_biUnion_finset fun B h => cw B h
  refine ⟨Subtype.val '' V, cv.isClosed.isCompact.image continuous_subtype_val, ?_,
    image_subset_iff.mpr (fun z _ => z.property), ?_, ?_⟩
  · have e : K \ Subtype.val '' V = Subtype.val '' Vᶜ := by
      ext z
      by_cases hz : z ∈ K <;> simp [hz,Subtype.exists]
    rw [e]
    exact (cv.compl.isClosed.isCompact.image continuous_subtype_val).isClosed
  · exact iUnion₂_subset fun B h => (sw B h).trans
      (image_subset _ (subset_iUnion₂_of_subset B h (Subset.refl _)))
  · rintro _ ⟨z,hz,rfl⟩
    obtain ⟨B,h,hz⟩ := mem_iUnion₂.mp hz
    exact tw B h ⟨z,hz,rfl⟩

theorem blocks_transfer (hk : IsCompact K) (s : Finset (Set ℂ))
    (hb : ∀ B ∈ s, Block K B) {c : ℝ} (good : Beats (⋃ B ∈ s, B) c) :
    Beats K c := by
  let L := ⋃ B ∈ s, B
  have cl : IsClosed L := (s.isCompact_biUnion fun B h => (block_compact hk (hb B h)).1).isClosed
  obtain ⟨X,Y,cx,cy,hw,hx⟩ := good
  have H (h : ℝ) (hh : 0 < h) := blocks_neighborhood hk s hb
    isOpen_thickening (self_subset_thickening hh L)
  choose! F cf df sk sl su using H
  let D := planeDiv X Y
  have lim : Tendsto (fun h => ∫ z, (F h).indicator D z ∂diskArea) (𝓝[>] (0:ℝ))
      (𝓝 (∫ z, L.indicator D z ∂diskArea)) := by
    have hi : Integrable D diskArea := div_integrable cx cy
    apply tendsto_integral_filter_of_dominated_convergence (F := fun h => (F h).indicator D)
      (fun z => ‖D z‖) _ _ hi.norm
    · filter_upwards with z
      apply tendsto_const_nhds.congr'
      by_cases hz : z ∈ L
      · filter_upwards [self_mem_nhdsWithin] with h hh
        simp [hz,sl h hh hz]
      obtain ⟨ε,hε,he⟩ := Metric.isOpen_iff.mp cl.isOpen_compl z hz
      filter_upwards [Ioo_mem_nhdsGT hε] with h hh
      have hn : z ∉ F h := by
        intro h1
        obtain ⟨y,hy,hd⟩ := mem_thickening_iff.mp (su h hh.1 h1)
        exact he (mem_ball.mpr ((dist_comm y z).trans_lt (hd.trans hh.2))) hy
      simp [hn,hz]
    · filter_upwards [self_mem_nhdsWithin] with h hh
      exact (hi.indicator (cf h hh).measurableSet).aestronglyMeasurable
    · filter_upwards with h
      filter_upwards with z
      by_cases hy : z ∈ F h <;> simp [hy]
  obtain ⟨h,hh,he⟩ := ((show ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < x from self_mem_nhdsWithin).and (lim.eventually (lt_mem_nhds hx))).exists
  exact beats_enlarge (cf h hh) (sk h hh) (df h hh) ⟨X,Y,cx,cy,hw,he⟩

#print axioms blocks_neighborhood
#print axioms blocks_transfer
end Helson
