import BoxC

namespace TypicalBH
open Filter Topology

theorem chainLimit {d : ℕ} (f : BoxC d → ℂ) (hf : Continuous f) (θ : BoxC d)
    (p : ℕ → BoxC d) {r : ℝ} (hr : 0 < r)
    (hp : ∀ k i, |(θ i).val - (p k i).val| ≤ r*(1/2:ℝ)^k)
    {B : ℝ} (hb : 0 ≤ B)
    (h : ∀ k : ℕ, ‖f (p (k+1)) - f (p k)‖ ≤ B*(3/4:ℝ)^k) :
    ‖f θ - f (p 0)‖ ≤ 4*B := by
  have hlim : Tendsto p atTop (𝓝 θ) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_iff_dist_tendsto_zero.mpr
    have hr0 : Tendsto (fun k : ℕ => r * (1/2:ℝ)^k) atTop (𝓝 0) := by
      simpa [abs_of_pos hr] using (tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).const_mul |r|
    refine squeeze_zero (fun _ => dist_nonneg) (fun k => ?_) hr0
    rw [dist_comm, Subtype.dist_eq, Real.dist_eq]
    exact hp k i
  have bound (k : ℕ) :
      ‖f (p k) - f (p 0)‖ ≤ 4*B*(1-(3/4:ℝ)^k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      calc
        _ ≤ ‖f (p (k+1)) - f (p k)‖ + ‖f (p k) - f (p 0)‖ :=
          by simpa only [dist_eq_norm] using dist_triangle (f (p (k+1))) (f (p k)) (f (p 0))
        _ ≤ B*(3/4:ℝ)^k + 4*B*(1-(3/4:ℝ)^k) := add_le_add (h k) ih
        _ = _ := by rw [pow_succ]; ring
  apply le_of_tendsto ((hf.continuousAt.tendsto.comp hlim).sub
    (tendsto_const_nhds (x := f (p 0)))).norm
  exact Eventually.of_forall fun k => (bound k).trans
    (mul_le_of_le_one_right (by positivity) (sub_le_self _ (by positivity)))

#print axioms chainLimit
end TypicalBH

