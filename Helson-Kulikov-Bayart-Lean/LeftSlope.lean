import Helson

noncomputable section
namespace Helson
open Filter
open scoped Topology

theorem ramp_slope_limit {V : ℝ → ℝ} {t : ℝ} (hd : DifferentiableAt ℝ V t) :
    Tendsto (fun h => (V t - V (t-h)) / (h/(1+h))) (𝓝[>] (0:ℝ)) (𝓝 (deriv V t)) := by
  have hn : Tendsto (fun h : ℝ => -h) (𝓝[>] (0:ℝ)) (𝓝[<] (0:ℝ)) := by
    simpa using (tendsto_neg_nhdsGT (a := (0:ℝ)))
  have hi : Tendsto (fun h : ℝ => h) (𝓝[>] (0:ℝ)) (𝓝 (0:ℝ)) := nhdsWithin_le_nhds
  have ht := (hd.hasDerivAt.tendsto_slope_zero_left.comp hn).mul (hi.const_add 1)
  rw [add_zero, mul_one] at ht
  apply ht.congr
  intro h
  simp only [Function.comp_apply, smul_eq_mul, inv_neg, sub_eq_add_neg, div_eq_mul_inv, mul_inv_rev,
    inv_inv]
  ring

#print axioms ramp_slope_limit
end Helson
