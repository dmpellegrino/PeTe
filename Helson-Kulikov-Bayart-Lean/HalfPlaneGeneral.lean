import StripPartition
noncomputable section
namespace Helson
open Real Set MeasureTheory Filter Topology

/-- Integrate the lower bound on the derivative with a fixed error term. -/
theorem strip_increment_lower {V : ℝ → ℝ} {x T A W : ℝ} (h : x < T) (hm : Monotone V)
    (he : ∀ t ∈ Ioo x T, ∀ᶠ s in 𝓝[<] t, A ≤ slope V t s + W) :
    A ≤ slope V T x + W := by
  let B := max 0 (A-W)
  have hi : IntegrableOn (fun _ => B) (Ioc x T) volume :=
    integrableOn_const.mpr (Or.inr (by simp))
  have hd : ∀ᵐ t ∂volume.restrict (Ioo x T), ∃ d : ℝ, HasDerivAt V d t ∧ B ≤ d := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      ae_restrict_of_ae hm.ae_differentiableAt] with t ht dt
    refine ⟨_,dt.hasDerivAt,max_le (strip_nonnegative hm dt.hasDerivAt) ?_⟩
    apply ge_of_tendsto ((hasDerivAt_iff_tendsto_slope.mp dt.hasDerivAt).mono_left
      (nhdsLT_le_nhdsNE t))
    filter_upwards [he t ht] with s hs
    exact sub_le_iff_le_add.mpr hs
  have e := monotone_increment h (hm.monotoneOn _) hi (fun _ _ => le_max_left _ _) hd
  rw [setIntegral_const,Real.volume_real_Ioc_of_le h.le,smul_eq_mul,mul_comm] at e
  rw [slope_def_field,← neg_div_neg_eq,neg_sub,neg_sub]
  exact sub_le_iff_le_add.mp ((le_max_right _ _).trans ((le_div_iff₀ (sub_pos.mpr h)).mpr e))

theorem half_plane_general {c d l u : ℝ} (hc : 0 < c)
    {f g v : ℝ → ℝ → ℝ}
    (cf : Continuous f.uncurry) (cg : Continuous g.uncurry) (cv : Continuous v.uncurry)
    (dx : ∀ y x, HasDerivAt (f y) (g y x) x)
    (dy : ∀ y x, HasDerivAt (fun j => f j x) (v y x) y)
    (ends : ∀ y ∈ Ioo c d, f y l ≤ 0 ∧ f y u ≤ 0)
    (base : ∀ x ∈ Icc l u, f c x ≤ 0) (top : ∀ x ∈ Icc l u, f d x ≤ 0) :
    ∀ᵐ T : ℝ, 0 < T →
      2*√π*isoTarget (halfMass (halfLevel (stripBox c d l u) f T)) ≤
        deriv (stripVariation (stripBox c d l u) f g v) T := by
  have hm := strip_monotone (d := d) (l := l) (u := u) hc cf cg cv
  filter_upwards [hm.ae_differentiableAt] with T hd
  intro ht
  have lim := ((hasDerivAt_iff_tendsto_slope.mp hd.hasDerivAt).mono_left
    (nhdsLT_le_nhdsNE T)).add (strip_vanish (d := d) (l := l) (u := u) hc cf)
  rw [add_zero] at lim
  apply ge_of_tendsto lim
  filter_upwards [Ioo_mem_nhdsLT ht] with x hx
  apply strip_increment_lower hx.2 hm
  intro t hxt
  filter_upwards [strip_partition hc (hx.1.trans hxt.1) hxt.2 cf cg cv dx dy ends base top,
    Ioo_mem_nhdsLT hxt.1] with s h hs
  refine h.trans (add_le_add ?_ ?_)
  · rw [slope_def_field,← neg_div_neg_eq _ (s-t),neg_sub,neg_sub]
    exact div_le_div_of_nonneg_right (strip_increment hc hs.2.le cf cg cv) (sub_pos.mpr hs.2).le
  apply setIntegral_mono_set ((strip_weight hc).mono_set inter_subset_left)
    (Eventually.of_forall fun z => div_nonneg zero_le_one (sq_nonneg _))
  exact Eventually.of_forall fun z hz => ⟨hz.1,hs.1.trans hz.2.1,hz.2.2⟩

#print axioms half_plane_general
end Helson
