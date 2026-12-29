import Tail74
import GrowthC
namespace TypicalBH
open MeasureTheory Real Radial Filter Topology

theorem growingFrom75 (d : ℕ → ℕ) [∀ m, NeZero (d m)] (hd : Tendsto d atTop atTop)
    {C c : ℝ} (hc : 0 < c)
    (h75 : ∀ᶠ m : ℕ in atTop, ∀ n : ℕ, [NeZero n] → 4 ≤ n →
      tailD m n (C*√(1/(m:ℝ)+1/(n:ℝ))) ≤ exp (-c*n) + exp (-c*(full m n).card))
    {η : ℝ} (he : 0 < η) :
    Tendsto (fun m => tailD m (d m) η) atTop (𝓝 0) := by
  have ht : Tendsto (fun m => (d m:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hd
  have hN : Tendsto (fun m => ((full m (d m)).card:ℝ)) atTop atTop := by
    apply tendsto_natCast_atTop_atTop.comp
    apply tendsto_atTop_mono' _ _ tendsto_id
    filter_upwards [hd.eventually (eventually_ge_atTop 2)] with m hm
    rw [full_card m _ (NeZero.pos _)]
    exact (Nat.le_succ m).trans ((Nat.choose_succ_self_right m).symm.le.trans
      (Nat.choose_le_choose m (by omega)))
  have hl : Tendsto (fun m : ℕ => C*√(1/(m:ℝ)+1/(d m:ℝ))) atTop (𝓝 0) := by
    simpa only [ Pi.inv_apply,one_div,add_zero,sqrt_zero,mul_zero] using
      (((tendsto_natCast_atTop_atTop : Tendsto (fun m : ℕ => (m:ℝ)) atTop atTop).inv_tendsto_atTop).add ht.inv_tendsto_atTop).sqrt.const_mul C
  have lim {f : ℕ → ℝ} (hf : Tendsto f atTop atTop) :
      Tendsto (fun m => exp (-c*f m)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, neg_mul] using
      tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (hf.const_mul_atTop hc))
  have h := (lim ht).add (lim hN)
  rw [add_zero] at h
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ h
  filter_upwards [h75,hd.eventually (eventually_ge_atTop 4),hl.eventually (gt_mem_nhds he)]
    with m hb hn hm
  refine le_trans ?_ (hb (d m) hn)
  unfold tailD
  rw [← gaussian_direction]
  have : IsProbabilityMeasure ((gaussian (VecD m (d m))).map direction) :=
    Measure.isProbabilityMeasure_map measurable_direction.aemeasurable
  exact measureReal_mono (fun a ha => lt_trans hm ha)

#print axioms growingFrom75
end TypicalBH
