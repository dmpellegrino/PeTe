import ClockDecay
import FractionalPoisson
noncomputable section
namespace Helson
open MeasureTheory Real Set
variable {n : ℕ} {p κ : ℝ}

theorem fractional_energy (hp : 1 < p) (hk : 1 < κ) (hu : κ ≤ 2)
    (B : DiskHilbert n p) (i : Fin n) {t x D : ℝ}
    (ht : 0 ≤ t) (hx : 0 ≤ x) (hd : 0 ≤ D)
    (hg : ∀ θ, ‖B-turnOp hp (axisTurn i θ) B‖^2 ≤ D*fracGap κ (exp x) θ) :
    coordEnergy p (exp (-t)) i B ≤ 32*D*(exp (-t)*exp x)/(κ-1) := by
  letI := angle_probability (exp_pos (-t))
  have hi : Integrable (fracGap κ (exp x)) (angleMeasure (exp (-t))) := by
    apply (integrable_const (1:ℝ)).mono'
    · unfold fracGap
      exact (by fun_prop : Measurable (fun θ : ℝ =>
        min 1 ((exp x*‖(1:ℂ)-Complex.exp (θ*Complex.I)‖)^κ))).aestronglyMeasurable
    filter_upwards with θ
    rw [Real.norm_of_nonneg (show 0 ≤ fracGap κ (exp x) θ by unfold fracGap; positivity)]
    exact min_le_left _ _
  obtain ⟨ha,he⟩ := axis_integral hp (exp_pos (-t)) B i
  have h := integral_mono ha (hi.const_mul D) hg
  rw [he,integral_const_mul] at h
  have h1 := fractional_poisson (exp_pos (-t)) (exp_le_one_iff.mpr (neg_nonpos.mpr ht))
    hk hu (one_le_exp_iff.mpr hx)
  have h2 := h.trans (mul_le_mul_of_nonneg_left h1 hd)
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 2)
  exact h2.trans_eq (by ring)

namespace ClockData
variable (a : ClockData n p)

theorem fractional_time (hp : 1 < p) (hk : 1 < κ) (hu : κ ≤ 2)
    (G : DiskHilbert (n+1) p) (i : Fin (n+1)) (hr : 1 ≤ a.R) (hh : 0 ≤ a.H)
    {D : ℝ} (hd : 0 ≤ D)
    (hg : ∀ x : ℝ, 0 ≤ x → ∀ θ,
      let B := a.innerPart hp G i (clock a.H x)
      ‖B-turnOp hp (axisTurn i θ) B‖^2 ≤ D*fracGap κ (exp x) θ) :
    (∫ t in Ici a.start, a.remainderEnergy hp G i t) ≤
      (20000*D*exp (-a.H)/(κ-1))*(1/3) := by
  have hl : a.H ≤ a.start := by
    rw [start,← clock_eq hr]
    exact le_trans (by simp [clock]) (clock_mono a.H le_rfl (log_nonneg hr))
  let C := 20000*D*exp (-a.H)/(κ-1)
  have heps := sub_pos.mpr hk
  have hc : 0 ≤ C := by unfold C; positivity
  obtain ⟨hi,he⟩ := clock_integral a.H
  have hci : IntegrableOn (fun x => C * clockWeight a.H x) (Ici a.H) := hi.const_mul C
  refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun t =>
    show 0 ≤ a.remainderEnergy hp G i t from coord_nonneg hp (exp_pos _) i _)
    (hci.mono_set (Ici_subset_Ici.mpr hl)) ?_).trans ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
    obtain ⟨x,hx,ex⟩ := clock_range (hl.trans ht)
    have ht0 := hh.trans (hl.trans ht)
    subst t
    refine (fractional_energy hp hk hu _ i ht0 hx hd (hg x hx)).trans ?_
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (clock_decay a.H hx)
      (by positivity : 0 ≤ 32*D)) heps.le).trans_eq ?_
    unfold C
    ring
  · refine (setIntegral_mono_set hci ?_ (Filter.Eventually.of_forall (Ici_subset_Ici.mpr hl))).trans_eq ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
      exact mul_nonneg hc (rpow_nonneg (show 0 ≤ t+(1-a.H) by linarith [show a.H ≤ t from ht]) _)
    · rw [integral_const_mul,he]

#print axioms fractional_time
end ClockData
end Helson
