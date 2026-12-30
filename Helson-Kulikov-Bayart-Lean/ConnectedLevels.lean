import BlockTransfer
noncomputable section
namespace Helson
open MeasureTheory Set Filter Topology Metric

def ConnectedFlux : Prop :=
  ∀ K : Set ℂ, IsCompact K → K ⊆ ball (0:ℂ) 1 → IsConnected K → FluxAt K

theorem inner_blocks {K L : Set ℂ} (hl : IsCompact L) (hi : L ⊆ interior K) :
    ∃ s : Finset (Set ℂ), (∀ B ∈ s, Block K B) ∧ L ⊆ ⋃ B ∈ s, B := by
  classical
  have cover : L ⊆ ⋃ B ∈ {B | Block K B}, interior B := by
    intro z hz
    have h := hi hz
    obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h)
    have he := (convex_ball z r).isPreconnected.subset_connectedComponentIn
      (mem_ball_self hr) hs
    exact mem_iUnion₂.mpr ⟨connectedComponentIn K z, ⟨z,interior_subset h,rfl⟩,
      interior_maximal he isOpen_ball (mem_ball_self hr)⟩
  obtain ⟨s,hs,hf,he⟩ := hl.elim_finite_subcover_image (fun _ _ => isOpen_interior) cover
  refine ⟨hf.toFinset,fun B h => hs (hf.mem_toFinset.mp h),?_⟩
  intro z hz
  obtain ⟨B,h,hz⟩ := mem_iUnion₂.mp (he hz)
  exact mem_iUnion₂.mpr ⟨B,hf.mem_toFinset.mpr h,interior_subset hz⟩

theorem connected_inner_flux (geom : ConnectedFlux) {K L : Set ℂ}
    (hk : IsCompact K) (hs : K ⊆ ball (0:ℂ) 1) (hl : IsCompact L) (hi : L ⊆ interior K)
    {c : ℝ} (h : c < isoTarget (hypMass L)) : Beats K c := by
  obtain ⟨s,hb,he⟩ := inner_blocks hl hi
  have hsub : (⋃ B ∈ s, B) ⊆ K :=
    iUnion₂_subset fun B H => (block_compact hk (hb B H)).2.2
  have hc := s.isCompact_biUnion (fun B H => (block_compact hk (hb B H)).1)
  have hm : hypMass L ≤ hypMass (⋃ B ∈ s, B) := by
    apply integral_mono (hypMass_int hl (he.trans (hsub.trans hs))) (hypMass_int hc (hsub.trans hs))
    intro z
    by_cases hz : z ∈ L
    · simp [hz,he hz]
    rw [indicator_of_not_mem hz]
    exact indicator_nonneg (fun z _ => by unfold tauWeight; positivity) _
  apply blocks_transfer hk s hb
  apply blocks_flux hk hs _ s hb c (h.trans_le (isoTarget_mono (hypMass_pos L) hm))
  intro B H
  obtain ⟨h1,h2,h3⟩ := block_compact hk H
  exact geom B h1 (h3.trans hs) h2

theorem connected_levels (geom : ConnectedFlux) {g : ℂ → ℝ} (cg : Continuous g)
    (hs : tsupport g ⊆ ball (0:ℂ) 1) :
    ∀ᵐ t : ℝ, 0 < t → FluxAt {z | t ≤ g z} := by
  letI : IsFiniteMeasure diskArea := isFiniteMeasure_restrict.mpr measure_closedBall_lt_top.ne
  have cnt := Measure.countable_meas_level_set_pos (μ := diskArea) cg.measurable
  filter_upwards [(show 
    ∀ᵐ t : ℝ, ¬0 < diskArea {z | g z = t} from ae_iff.mpr (by simpa only [not_not] using cnt.measure_zero volume))] with t ht
  intro ht0
  let K := fun x : ℝ => {z | x ≤ g z}
  have sub {x : ℝ} (hx : 0 < x) : K x ⊆ tsupport g :=
    fun z hz => subset_tsupport g (ne_of_gt (hx.trans_le hz))
  have ck {x : ℝ} (hx : 0 < x) : IsCompact (K x) :=
    (tau_on_support hs).2.of_isClosed_subset (isClosed_le continuous_const cg) (sub hx)
  have it {x : ℝ} (hx : 0 < x) := hypMass_int (ck hx) ((sub hx).trans hs)
  have lim : Tendsto (fun x => hypMass (K x)) (𝓝[>] t) (𝓝 (hypMass (K t))) := by
    apply tendsto_integral_filter_of_dominated_convergence (F := fun x => (K x).indicator tauWeight)
      ((K t).indicator tauWeight) _ _ (it ht0)
    · have hn : ∀ᵐ z ∂diskArea, g z ≠ t := by
        rw [ae_iff]
        simpa using nonpos_iff_eq_zero.mp (not_lt.mp ht)
      filter_upwards [hn] with z hz
      apply tendsto_const_nhds.congr'
      rcases lt_or_gt_of_ne hz with he|he
      · filter_upwards [self_mem_nhdsWithin] with x hx
        simp [K,not_le.mpr he,not_le.mpr (he.trans (show t < x from hx))]
      · filter_upwards [Ioo_mem_nhdsGT he] with x hx
        simp [K,he.le,hx.2.le]
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact (it (ht0.trans hx)).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with x hx
      filter_upwards with z
      by_cases h : z ∈ K x
      · have he : z ∈ K t := (show t < x from hx).le.trans (show x ≤ g z from h)
        simp [h,he, Real.norm_of_nonneg (show 0 ≤ tauWeight z by unfold tauWeight; positivity)]
      rw [indicator_of_not_mem h,norm_zero]
      exact indicator_nonneg (fun z _ => by unfold tauWeight; positivity) _
  intro c hc
  have ct : Continuous isoTarget := by unfold isoTarget; fun_prop
  obtain ⟨x,hx,he⟩ := ((show ∀ᶠ x in 𝓝[>] t, t < x from self_mem_nhdsWithin).and
    ((ct.continuousAt.tendsto.comp lim).eventually (lt_mem_nhds hc))).exists
  apply connected_inner_flux geom (ck ht0) ((sub ht0).trans hs) (ck (ht0.trans hx)) _ he
  exact fun z hz => interior_maximal (show {w | t < g w} ⊆ K t from fun w h => (show t < g w from h).le)
    (isOpen_lt continuous_const cg) (show t < g z from hx.trans_le hz)

#print axioms inner_blocks
#print axioms connected_inner_flux
#print axioms connected_levels
end Helson
