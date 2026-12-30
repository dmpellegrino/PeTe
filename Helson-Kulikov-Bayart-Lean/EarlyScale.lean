import PolynomialEarly
noncomputable section
namespace Helson
open MeasureTheory Real Set
variable {n : ℕ} {p : ℝ}

theorem masked_gain (B : OneDisk p) {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t)
    (hg : ∀ θ, oneGap B θ ≤ 512*(exp x)^2*(1-cos θ)*‖B‖^2) :
    oneEnergy (exp (-t)) B ≤ 6144*exp (-t)*exp x*‖B‖^2 := by
  have h1 (θ) : oneGap B θ ≤ 512*‖B‖^2 := by
    have h := norm_sub_le B (oneTurn p θ B)
    rw [LinearIsometry.norm_map] at h
    unfold oneGap
    nlinarith only [pow_le_pow_left₀ (norm_nonneg _) h 2, sq_nonneg ‖B‖]
  have h2 (θ) : (exp (-x))^2 * oneGap B θ ≤ 512*‖B‖^2*(1-cos θ) := by
    refine (mul_le_mul_of_nonneg_left (hg θ) (sq_nonneg _)).trans_eq ?_
    rw [exp_neg]
    field_simp
    <;> ring
  refine (energy_gain (exp_pos _) (exp_le_one_iff.mpr (neg_nonpos.mpr ht))
    (exp_pos _) (exp_le_one_iff.mpr (neg_nonpos.mpr hx)) B h1 h2).trans_eq ?_
  rw [exp_neg x,div_inv_eq_mul]
  ring

namespace ClockData
variable (a : ClockData n p)

theorem early_scale (hw : ∀ i, ‖a.w i‖ < 1) (hr : 1 ≤ a.R) (i : Fin (n+1)) {t : ℝ}
    (ht : t ∈ Ico a.start (a.onset i)) :
    a.onset i = clock a.H (log (diskK a.w i)) ∧
    ∃ x ∈ Icc 0 (log (diskK a.w i)), clock a.H x = t := by
  have hu : t < clock a.H (log (diskK a.w i)) :=
    (lt_max_iff.mp ht.2).resolve_left (not_lt.mpr ht.1)
  have hl : clock a.H (log a.R) ≤ t := by rw [clock_eq hr]; exact ht.1
  have h0 := log_nonneg (diskK_ge hw i)
  have hm : ContinuousOn (clock a.H) (Icc 0 (log (diskK a.w i))) := by
    unfold clock
    exact (continuousOn_const.add continuousOn_id).add (continuousOn_const.mul
      ((continuousOn_const.add continuousOn_id).log (fun x hx => by
        change 1+x ≠ 0
        linarith [hx.1])))
  refine ⟨max_eq_right (ht.1.trans hu.le),?_⟩
  exact intermediate_value_Icc h0 hm ⟨(clock_mono _ le_rfl (log_nonneg hr)).trans hl,hu.le⟩

#print axioms early_scale
end ClockData
end Helson
