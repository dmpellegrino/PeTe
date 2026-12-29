import GrowthD
namespace TypicalBH
open MeasureTheory Real Radial Filter Topology
theorem limitD (d : ℕ → ℕ) [∀ m, NeZero (d m)] (hd : Tendsto d atTop atTop) (r : ℝ) :
    Tendsto (fun m : ℕ => (2/r)*√(exp 1*(1/(m:ℝ)+1/(d m:ℝ)))) atTop (𝓝 0) ∧
    Tendsto (fun m : ℕ => 2 / ((full m (d m)).card:ℝ)) atTop (𝓝 0) := by
  have ht : Tendsto (fun m => (d m:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hd
  have hN : Tendsto (fun m => ((full m (d m)).card:ℝ)) atTop atTop := by
    apply tendsto_natCast_atTop_atTop.comp
    apply tendsto_atTop_mono' _ _ tendsto_id
    filter_upwards [hd.eventually (eventually_ge_atTop 2)] with m hm
    rw [full_card m _ (NeZero.pos _)]
    exact (Nat.le_succ m).trans ((Nat.choose_succ_self_right m).symm.le.trans
      (Nat.choose_le_choose m (by omega)))
  have hl : Tendsto (fun m : ℕ => √(1/(m:ℝ)+1/(d m:ℝ))) atTop (𝓝 0) := by
    simpa only [ Pi.inv_apply,one_div,add_zero,sqrt_zero,mul_zero] using
      (((tendsto_natCast_atTop_atTop : Tendsto (fun m : ℕ => (m:ℝ)) atTop atTop).inv_tendsto_atTop).add ht.inv_tendsto_atTop).sqrt
  constructor
  · simp_rw [sqrt_mul (exp_pos 1).le]
    simpa using (hl.const_mul (√(exp 1))).const_mul (2/r)
  · exact tendsto_const_nhds.div_atTop hN
#print axioms limitD
end TypicalBH
