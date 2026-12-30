import HalfPlaneGeneral
noncomputable section
namespace Helson
open MeasureTheory Set Filter Topology
open scoped Real

def cay (z : ℂ) := (1-z)/(1+z)
def cayD (z : ℂ) := -2/(1+z)^2

theorem cay_ne {z : ℂ} (h : 0 < z.re) : 1+z ≠ 0 := by
  intro e
  have := congrArg Complex.re e
  simp at this
  linarith

theorem cay_inv {z : ℂ} (h : 1+z ≠ 0) : cay (cay z) = z := by
  have hn : 1+(1-z)/(1+z) ≠ 0 := by
    intro e
    field_simp at e
  unfold cay
  rw [div_eq_iff hn]
  field_simp
  ring

theorem cay_balance {z : ℂ} (h : 1+z ≠ 0) :
    1-‖cay z‖^2 = 2*z.re*‖cayD z‖ := by
  have hn := norm_ne_zero_iff.mpr h
  have e : ‖1+z‖^2 - ‖1-z‖^2 = 4*z.re := by
    simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,
      Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im]
    ring
  unfold cay cayD
  rw [norm_div,div_pow,norm_div,norm_pow,norm_neg,Complex.norm_ofNat]
  field_simp
  linarith

theorem cay_pos {z : ℂ} (h : ‖z‖ < 1) : 0 < (cay z).re := by
  have hn : 1+z ≠ 0 := by
    intro e
    have he : z = -1 := by linear_combination e
    simp [he] at h
  have hd := Complex.normSq_pos.mpr hn
  rw [cay, Complex.div_re,← add_div]
  apply div_pos _ hd
  have he : Complex.normSq z < 1 := by
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg z]
  simp only [Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.sub_re,
    Complex.sub_im,Complex.one_re,Complex.one_im] at he ⊢
  nlinarith

theorem cay_disk {z : ℂ} (h : 0 < z.re) : ‖cay z‖ < 1 := by
  have hn := cay_ne h
  have hp : 0 < ‖cayD z‖ := norm_pos_iff.mpr (div_ne_zero (by norm_num) (pow_ne_zero _ hn))
  have he := cay_balance hn
  nlinarith [show 0 < 2*z.re*‖cayD z‖ by positivity]

theorem cay_deriv {z : ℂ} (h : 0 < z.re) : HasDerivAt cay (cayD z) z := by
  convert ((hasDerivAt_id' z).const_sub 1).div ((hasDerivAt_id' z).const_add 1)
    (cay_ne h) using 1
  unfold cayD
  ring

theorem cay_ball_ne {z : ℂ} (h : ‖z‖ < 1) : 1+z ≠ 0 := by
  intro e
  have he : z = -1 := by linear_combination e
  simp [he] at h

def cayBox (g : ℂ → ℝ) (c d l u : ℝ) :=
  ∀ z ∈ tsupport g, (cay z).re ∈ Ioo c d ∧ (cay z).im ∈ Ioo l u

theorem cay_box {g : ℂ → ℝ} (hs : tsupport g ⊆ Metric.ball (0:ℂ) 1) :
    ∃ c d l u, 0 < c ∧ cayBox g c d l u := by
  let S := insert (0:ℂ) (tsupport g)
  have hk : IsCompact S := (tau_on_support hs).2.insert 0
  have hn : S.Nonempty := ⟨0,mem_insert _ _⟩
  have hd : ∀ z ∈ S, ‖z‖ < 1 := by
    rintro z (rfl|hz)
    · simp
    simpa using hs hz
  have cf : ContinuousOn cay S := (continuousOn_const.sub continuousOn_id).div
    (continuousOn_const.add continuousOn_id) (fun z hz => cay_ball_ne (hd z hz))
  have cr := Complex.continuous_re.comp_continuousOn cf
  have ci := Complex.continuous_im.comp_continuousOn cf
  obtain ⟨a,ha,hmin⟩ := hk.exists_isMinOn hn cr
  obtain ⟨b,_,hmax⟩ := hk.exists_isMaxOn hn cr
  obtain ⟨p,_,hlo⟩ := hk.exists_isMinOn hn ci
  obtain ⟨q,_,hhi⟩ := hk.exists_isMaxOn hn ci
  have hp := cay_pos (hd a ha)
  refine ⟨(cay a).re/2,(cay b).re+1,(cay p).im-1,(cay q).im+1,by positivity,?_⟩
  intro z hz
  have he : z ∈ S := Or.inr hz
  exact ⟨⟨(half_lt_self hp).trans_le (hmin he),(hmax he).trans_lt (lt_add_one _)⟩,
    ⟨(sub_one_lt _).trans_le (hlo he),(hhi he).trans_lt (lt_add_one _)⟩⟩

#print axioms cay_balance
#print axioms cay_box
end Helson
