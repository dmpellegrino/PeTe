import Qudit_V10_ExponentArithmetic
import Mathlib.Topology.Algebra.Order.LiminfLimsup
open scoped Topology
open Filter
namespace QuditExponentLimsup
/-- Final exponent consequence, for an arbitrary nonnegative sequence C_d,K
    satisfying the verified fixed-degree upper bound. -/
theorem beta_bound (C K : ℝ) (hC : 0 ≤ C) (hK : 0 < K)
    (N : ℕ → ℝ) (hN : ∀ d, 0 ≤ N d)
    (hbound : ∀ d : ℕ, 0 < d → N d ≤ C^d * K^(((d:ℝ)+3)/4)) :
    limsup (fun d : ℕ => N d ^ (1/(d:ℝ))) atTop ≤ C * K^(1/4:ℝ) := by
  let u : ℕ → ℝ := fun d => N d ^ (1/(d:ℝ))
  let v : ℕ → ℝ := fun d => C * K^(1/4:ℝ) * K^(3/(4*(d:ℝ)))
  have hlim : Tendsto v atTop (𝓝 (C * K^(1/4:ℝ))) := by
    simpa only [mul_one] using (QuditExponentArithmetic.residual_tendsto_one K hK).const_mul
      (C * K^(1/4:ℝ))
  have hle : u ≤ᶠ[atTop] v := by
    filter_upwards [eventually_gt_atTop (0:ℕ)] with d hd
    exact QuditExponentArithmetic.root_bound d hd K C (N d) hK hC (hN d) (hbound d hd)
  have hlow : IsCoboundedUnder (· ≤ ·) atTop u :=
    isCoboundedUnder_le_of_le (atTop : Filter ℕ) (f := u) (x := 0)
      (fun d => Real.rpow_nonneg (hN d) _)
  change limsup u atTop ≤ _
  rw [← hlim.limsup_eq]
  exact limsup_le_limsup hle hlow hlim.isBoundedUnder_le
end QuditExponentLimsup
#print axioms QuditExponentLimsup.beta_bound
