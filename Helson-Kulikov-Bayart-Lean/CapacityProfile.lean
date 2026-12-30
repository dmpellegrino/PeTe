import BandEnergy
import BandSlope
import BandLimit
import SmoothRamp
import TruncatedTails

noncomputable section
namespace Helson
open MeasureTheory
open scoped Real

theorem profile_of_capacity (geom : DiskCapacity) {p : ℝ} (hp : 1 < p)
    {f : ℂ → ℝ} (cf : Continuous f) (h : DiskPotential p (fun z => diskV p z * f z)) :
    LevelProfile p (fun z => diskV p z * f z) := by
  let u := fun z => diskV p z * f z
  apply profile_of_bands hp cf
  intro m a b ha hab
  have hi : Integrable (fun z => if a ≤ u z then tauWeight z else 0) diskArea :=
    positive_level_integrable (weighted_integrable hp cf) ha
      (measurableSet_le measurable_const h.cont.measurable) (fun _ hz => hz)
  apply band_limit ha hab hp (closedTail_nonneg u b) (closedTail_anti hp cf ha (ha.trans hab) hab.le)
  intro r hr hrb
  obtain ⟨γ,hc,hg,hd,hl,hh⟩ := exists_ramp hab hr hrb
  let g := diskExt (fun w => γ (u w))
  have hreg : ContDiff ℝ 1 g ∧ tsupport g ⊆ Metric.ball (0:ℂ) 1 :=
    diskExt_data h.cont h.boundary ha (fun z hz => hl _ hz) (fun _ hz => ramp_regular h hc hz)
  have he (z : ℂ) (hz : ‖z‖ < 1) : g z = γ (u z) := if_pos hz
  obtain ⟨hlow,hupp⟩ := truncated_tails hp cf ha hab hr hreg.1.continuous
    (fun z hz ht => (he z hz).trans (hl _ ht)) (fun z hz ht => (he z hz).trans (hh _ ht))
  refine ⟨closedTail g r, layerTail g 0, ∫ z, planeEnergy g z ∂diskArea,
    hlow, hupp, integral_nonneg (fun _ => add_nonneg (sq_nonneg _) (sq_nonneg _)), ?_,
    band_energy hp h ha hab hc hg hd hl hh hi⟩
  apply geom g hreg.1 hreg.2 _ r hr
  · intro z
    by_cases hz : ‖z‖ < 1
    · rw [he z hz]
      rcases le_total b (u z) with hz'|hz'
      · exact (hh _ hz').le
      · have hm := monotone_of_deriv_nonneg (hc.differentiable le_rfl) (fun x => (hd x).1)
        exact (hm hz').trans (hh _ le_rfl).le
    · simp only [g, diskExt, if_neg hz, hr.le]
  · intro z
    by_cases hz : ‖z‖ < 1
    · rw [he z hz]
      exact (hg _).1
    · simp only [g, diskExt, if_neg hz, le_refl]

#print axioms profile_of_capacity
end Helson
