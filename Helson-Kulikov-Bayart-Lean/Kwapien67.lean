import Lower67
import Mathlib.Analysis.SpecialFunctions.Choose
noncomputable section
namespace Helson
open Real Filter Topology Asymptotics

def normalized67 (n m : ℕ) :=
  kwapien67 n m ((m.factorial : ℝ) / √((n:ℝ)^m) : ℝ)

theorem kwapien_limit67 (m : ℕ) (w : ℝ) :
    Tendsto (fun n => ∑ a ∈ (normalized67 n m).support,
      coeffMass64 w (normalized67 n m) a) atTop (𝓝 ((m.factorial:ℝ)/(1+w)^m)) := by
  have hf : 0 < (m.factorial : ℝ) := by exact_mod_cast m.factorial_pos
  have hz : ∀ᶠ n : ℕ in atTop, (n:ℝ)^m/(m.factorial:ℝ) ≠ 0 := by
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    positivity
  have h := (isEquivalent_iff_tendsto_one hz).mp (isEquivalent_choose m)
  have ht := h.mul_const ((m.factorial:ℝ)/(1+w)^m)
  rw [one_mul] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have hc : 0 < (m.factorial:ℝ) / √((n:ℝ)^m) := by positivity
  unfold normalized67
  rw [kwapien_mass67 n m (Complex.ofReal_ne_zero.mpr hc.ne'),Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos hc,div_pow,Real.sq_sqrt (by positivity)]
  simp only [Pi.div_apply,div_eq_mul_inv,mul_inv_rev,inv_inv]
  ring

theorem kwapien_L2_limit67 (m : ℕ) :
    Tendsto (fun n => haarMass64 2 (normalized67 n m)) atTop (𝓝 (m.factorial:ℝ)) := by
  simp_rw [← endpoint_two64]
  simpa using kwapien_limit67 m (2/2-1)
#print axioms kwapien_limit67
#print axioms kwapien_L2_limit67
end Helson
