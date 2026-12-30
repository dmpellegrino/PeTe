import StabilityScale
import CutPoint
import LocalScale
import RadialCancel

noncomputable section
namespace Helson
open MeasureTheory

variable {p C : ℝ}

theorem small_center_gap (hp : 1 < p) (hu : p ≤ 2) (hc : 1 ≤ C)
    (g : ℂ → ℝ) (mg : Measurable g) (hb : g 0 ≤ 1)
    (hmax : ∀ z : ℂ, ‖z‖ ≤ 1 → diskV p z * g z ≤ g 0)
    (cuts : DiskCuts p g) (he : LocalExpansion C g)
    (hsupp : 1-g 0 ≤ splitDeficit C → ∀ z : ℂ, 3*localRadius C ≤ ‖z‖ → ‖z‖ ≤ 1 →
      diskV p z * g z ≤ threshold p (localRadius C))
    (hsmall : 1-g 0 ≤ splitDeficit C) :
    (1-g 0)*(localRadius C)^4/64 ≤ diskDeficit p g := by
  let δ := 1-g 0
  let r := localRadius C
  have hd : 0 ≤ δ := sub_nonneg.mpr hb
  obtain ⟨hr,hs,hrc⟩ := radius_control hc
  obtain ⟨H,dh,h0,hloc⟩ := he
  have hδ : δ ≤ r^4 := hsmall
  have hout := hsupp hsmall
  have hin (z : ℂ) (hz : ‖z‖ ≤ 3*r) :
      g z ≤ 1-δ/2+(H z).re ∧ (diskV p z*g z-diskV p z)^2 ≤ δ*r^2/1024 := by
    have hz' : ‖z‖ ≤ 1/4 := hz.trans (by unfold r; linarith)
    obtain ⟨ha,hl,hb'⟩ := hloc z hz'
    have hz2 : ‖z‖^2 ≤ 1 := by nlinarith [norm_nonneg z]
    have hv : 0 ≤ diskV p z := Real.rpow_nonneg (sub_nonneg.mpr hz2) _
    have hv' : diskV p z ≤ 1 :=
      (threshold_bounds hp hu hz2).2.trans (sub_le_self _ (sq_nonneg _))
    refine local_square hd hc hr hrc hδ hv hv' (R := g z-g 0-(H z).re)
      (by unfold δ; ring) ?_ hl ?_
    · exact ha.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hz 2)
        (mul_nonneg (zero_le_one.trans hc) (Real.sqrt_nonneg _)))
    exact hb'.trans (mul_le_mul_of_nonneg_left hz (mul_nonneg (zero_le_one.trans hc) hd))
  have hi := diff_integrable hp hu hr hs g mg (fun z hz => (hmax z hz).trans hb) hout
  have mF : Measurable (cutSlope p r) := by unfold cutSlope diskV tauWeight; fun_prop
  have bF := slope_bdd hp hu hr hs
  have ha := radial_cancel H dh h0 (cutSlope p r) mF bF
    (by intros; simp only [cutSlope, diskV, tauWeight, turn_norm])
  have hl := integrate_gap hr hs hd _ _ hi (weighted_real_integrable H dh _ mF bF) ha
    (cut_point hp hu hr hs hd g H hout hin)
  have ht : threshold p r ∈ Set.Ioc (0:ℝ) 1 := by
    have ht' := threshold_bounds hp hu (show r^2 ≤ 1 by unfold r; nlinarith)
    constructor
    · exact lt_of_lt_of_le (by unfold r; nlinarith : 0 < 1-2*r^2) ht'.1
    exact ht'.2.trans (sub_le_self _ (sq_nonneg _))
  exact hl.trans ((le_mul_of_one_le_right ((by positivity : 0 ≤ δ*r^4/64).trans hl)
    hp.le).trans (cuts _ ht))

theorem centered_from_cuts (hp : 1 < p) (hu : p ≤ 2) (hc : 1 ≤ C)
    (g : ℂ → ℝ) (mg : Measurable g) (ng : ∫ z, g z ∂bergman p = 1)
    (hb : g 0 ≤ 1) (hmax : ∀ z : ℂ, ‖z‖ ≤ 1 → diskV p z * g z ≤ g 0)
    (cuts : DiskCuts p g) (he : LocalExpansion C g)
    (hsupp : 1-g 0 ≤ splitDeficit C → ∀ z : ℂ, 3*localRadius C ≤ ‖z‖ → ‖z‖ ≤ 1 →
      diskV p z * g z ≤ threshold p (localRadius C)) :
    1 - g 0 ≤ stabilityConstant C * diskDeficit p g := by
  have hpos := center_positive hp g ng hmax
  exact two_ranges hc (sub_nonneg.mpr hb)
    (cubic_cut hp hu g hpos.le hb hmax (cuts _ ⟨hpos, hb⟩))
    (small_center_gap hp hu hc g mg hb hmax cuts he hsupp)

#print axioms small_center_gap
#print axioms centered_from_cuts
end Helson
