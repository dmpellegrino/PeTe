import PolynomialKernel
noncomputable section
namespace Helson
open MeasureTheory Real Set

theorem clock_range {H t : ℝ} (ht : H ≤ t) : ∃ x : ℝ, 0 ≤ x ∧ clock H x = t := by
  have h0 := sub_nonneg.mpr ht
  have hm : ContinuousOn (clock H) (Icc 0 (t-H)) := by
    unfold clock
    exact (continuousOn_const.add continuousOn_id).add (continuousOn_const.mul
      ((continuousOn_const.add continuousOn_id).log (fun x hx => by
        change 1+x ≠ 0
        linarith [hx.1])))
  have hl : clock H 0 ≤ t := by simpa [clock] using ht
  have hu : t ≤ clock H (t-H) := by
    unfold clock
    linarith [log_nonneg (show 1 ≤ 1+(t-H) by linarith)]
  obtain ⟨x,hx,e⟩ := intermediate_value_Icc h0 hm ⟨hl,hu⟩
  exact ⟨x,hx.1,e⟩

def clockWeight (H t : ℝ) := (t+(1-H))^(-4 : ℝ)

theorem clock_integral (H : ℝ) :
    IntegrableOn (clockWeight H) (Ici H) ∧ (∫ t in Ici H, clockWeight H t) = 1/3 := by
  have he : (∫ t in Ici H, clockWeight H t) = 1/3 := by
    rw [← integral_indicator measurableSet_Ici]
    have h : (Ici H).indicator (clockWeight H) =
        fun t => (Ici (1:ℝ)).indicator (fun x => x^(-4 : ℝ)) (t+(1-H)) := by
      funext t
      simp only [indicator,mem_Ici,clockWeight,show (1:ℝ) ≤ t+(1-H) ↔ H ≤ t by constructor <;> intro <;> linarith]
    rw [h,integral_add_right_eq_self,integral_indicator measurableSet_Ici,
      ← restrict_Ioi_eq_restrict_Ici,integral_Ioi_rpow_of_lt (by norm_num) (by norm_num)]
    norm_num
  refine ⟨?_,he⟩
  by_contra h
  rw [integral_undef h] at he
  norm_num at he

theorem clock_decay (H : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    exp (-clock H x)*exp x ≤ 625*exp (-H)*clockWeight H (clock H x) := by
  have hl := log_nonneg (show 1 ≤ 1+x by linarith)
  have h1 : 0 < clock H x+(1-H) := by unfold clock; linarith
  have h2 : clock H x+(1-H) ≤ 5*(1+x) := by
    unfold clock
    linarith [log_le_sub_one_of_pos (show 0 < 1+x by linarith)]
  have he : exp (-clock H x)*exp x = exp (-H)/(1+x)^4 := by
    rw [← exp_add,show -clock H x+x = -H-4*log (1+x) by unfold clock; ring,exp_sub,
      show (4:ℝ)*log (1+x) = log ((1+x)^4) by rw [log_pow]; norm_num,exp_log (by positivity)]
  rw [he,clockWeight,rpow_neg h1.le,show (4:ℝ) = (4:ℕ) by norm_num,rpow_natCast,
    ← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h1.le h2 4) (exp_pos (-H)).le]

#print axioms clock_decay
end Helson
