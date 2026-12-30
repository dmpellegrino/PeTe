import LaplaceRules

noncomputable section
namespace Helson
open Filter Topology Set

theorem second_on_line_min {f : ℂ → ℝ} {z : ℂ} (hf : ContDiffAt ℝ 2 f z)
    (hm : IsLocalMin f z) (v : ℂ) : 0 ≤ fderiv ℝ (fderiv ℝ f) z v v := by
  let L := fun t : ℝ => z + t • v
  have e0 : L 0 = z := by simp [L]
  have hL (t : ℝ) : HasDerivAt L v t := by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const v).const_add z
  let F := f ∘ L
  let d := fun t : ℝ => fderiv ℝ f (L t) v
  have ht : Tendsto L (𝓝 0) (𝓝 z) := by
    rw [← e0]
    exact (hL 0).continuousAt
  have hd : ∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt F (d t) t := by
    filter_upwards [ht.eventually (hf.eventually (by simp))] with t h
    exact (h.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t (hL t)
  have hm' : ∀ᶠ t in 𝓝 (0:ℝ), F 0 ≤ F t := by
    change ∀ᶠ t in 𝓝 (0:ℝ), f (L 0) ≤ f (L t)
    rw [e0]
    exact ht.eventually hm
  have h0 : d 0 = 0 := by simp [d, e0, hm.fderiv_eq_zero]
  have hdd : HasDerivAt d (fderiv ℝ (fderiv ℝ f) z v v) 0 := by
    have h := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt le_rfl
    have he := h.hasFDerivAt.comp_hasDerivAt_of_eq 0 (hL 0) e0.symm
    simpa only [map_zero, add_zero, Function.comp_apply] using he.clm_apply (hasDerivAt_const 0 v)
  by_contra! hneg
  have he : ∀ᶠ t in 𝓝[>] (0:ℝ), HasDerivAt F (d t) t ∧ F 0 ≤ F t ∧ d t < 0 := by
    filter_upwards [hd.filter_mono nhdsWithin_le_nhds, hm'.filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin, hdd.tendsto_slope_zero_right.eventually (gt_mem_nhds hneg)] with t hd' hb ht' hs
    refine ⟨hd', hb, ?_⟩
    change t⁻¹ • (d (0+t) - d 0) < 0 at hs
    rw [zero_add, h0, sub_zero, smul_eq_mul] at hs
    exact neg_of_mul_neg_right hs (inv_nonneg.mpr (show 0 < t from ht').le)
  obtain ⟨r,hr,he'⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp he
  have hc : ContinuousOn F (Icc 0 r) := by
    intro t ht'
    rcases ht'.1.eq_or_lt with h|h
    · subst t
      exact hd.self_of_nhds.continuousAt.continuousWithinAt
    · exact (he' ⟨h,ht'.2⟩).1.continuousAt.continuousWithinAt
  obtain ⟨c,hc',hder⟩ := exists_hasDerivAt_eq_slope F d hr hc
    (fun _ hx => (he' ⟨hx.1,hx.2.le⟩).1)
  have hf' := (he' (show r ∈ Ioc 0 r from ⟨hr,le_rfl⟩)).2.1
  have hn : d c < 0 := (he' ⟨hc'.1,hc'.2.le⟩).2.2
  rw [hder] at hn
  exact (not_le.mpr hn) (div_nonneg (sub_nonneg.mpr hf') (sub_nonneg.mpr (show 0 < r from hr).le))

theorem planeLap_min {f : ℂ → ℝ} {z : ℂ} (hf : ContDiffAt ℝ 2 f z)
    (hm : IsLocalMin f z) : 0 ≤ planeLap f z :=
  add_nonneg (second_on_line_min hf hm 1) (second_on_line_min hf hm Complex.I)

#print axioms second_on_line_min
#print axioms planeLap_min
end Helson
