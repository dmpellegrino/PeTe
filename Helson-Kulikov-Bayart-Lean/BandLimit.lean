import Helson

noncomputable section
namespace Helson
open Filter
open scoped Real Topology

/-- Pass from the truncated bands to the full interval by taking the left limit of
the height of the truncation. -/
theorem band_limit {a b p M N : ℝ} (_ha : 0 < a) (hab : a < b) (_hp : 1 < p)
    (hn : 0 ≤ N) (hm : N ≤ M)
    (h : ∀ r : ℝ, 0 < r → r < b-a → ∃ L U E : ℝ, N ≤ L ∧ U ≤ M ∧ 0 ≤ E ∧
      4*π*r^2 * (L * (1+L)) ≤ (U-L)*E ∧ E ≤ b * (4*π*p * (b-a) * M)) :
    (b-a) * (N * (1+N)) ≤ (M-N)*(b*p*M) := by
  have hd := sub_pos.mpr hab
  let f := fun r : ℝ => 4*π*r^2 * (N*(1+N))
  have hlim : Tendsto f (𝓝[<] (b-a)) (𝓝 (f (b-a))) :=
    ((show Continuous f by unfold f; fun_prop).tendsto _).mono_left nhdsWithin_le_nhds
  have he : f (b-a) ≤ (M-N) * (b * (4*π*p * (b-a) * M)) := by
    apply le_of_tendsto hlim
    filter_upwards [Ioo_mem_nhdsLT hd] with r hr
    obtain ⟨L,U,E,hL,hU,hE,hl,hu⟩ := h r hr.1 hr.2
    have hN : N*(1+N) ≤ L*(1+L) :=
      mul_le_mul hL (add_le_add le_rfl hL) (by positivity) (hn.trans hL)
    exact ((mul_le_mul_of_nonneg_left hN (show 0 ≤ 4*π*r^2 by positivity)).trans hl).trans
      (mul_le_mul (sub_le_sub hU hL) hu hE (sub_nonneg.mpr hm))
  refine le_of_mul_le_mul_left ?_ (show 0 < 4*π*(b-a) by positivity)
  unfold f at he
  linarith only [he]

#print axioms band_limit
end Helson
