import APSS_TheoremACrossAggregate

open Set MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
namespace APSS
noncomputable section
set_option maxHeartbeats 1600000

/-- For a heavy row, the normalized clipping variables carry total second
moment at most one. The resulting row r-th moment is bounded by the sum of
the entrywise r-th moments, with a constant independent of row length. -/
theorem cross_heavy_row_complete {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (z : ι → Ω → ℝ)
    (hm : ∀ j, Measurable (z j)) (hind : iIndepFun z μ)
    (hi : ∀ j, Integrable (fun ω => (z j ω)^2) μ)
    (hvar : (∑ j, ∫ ω, (z j ω)^2 ∂μ) ≤ 1)
    (f : ι → ℝ → ℝ) (hf : ∀ j, Measurable (f j))
    (hcut : ∀ j x, f j x ≠ 0 → 1 ≤ x^2)
    {s r : ℝ} (hs : 0 < s) (hsr : s < r)
    (k : ℕ) (hk : r/s-1 ≤ k)
    (hW : ∀ j, Integrable (fun ω => |f j (z j ω)|^r) μ) :
    Integrable (fun ω => (∑ j, |f j (z j ω)|^s)^(r/s)) μ ∧
      (∫ ω, (∑ j, |f j (z j ω)|^s)^(r/s) ∂μ) ≤
        ((k.factorial:ℝ)*Real.exp (Real.exp 1)) * ∑ j, ∫ ω, |f j (z j ω)|^r ∂μ := by
  let T : ι → Ω → ℝ := fun j ω => min ((z j ω)^2) 1
  let W : ι → Ω → ℝ := fun j ω => f j (z j ω)
  let d := r/s-1
  let C := (k.factorial:ℝ)*Real.exp (Real.exp 1)
  have hd : 0 < d := sub_pos.mpr ((lt_div_iff₀ hs).2 (by simpa using hsr))
  have hT (j : ι) (ω : Ω) : 0 ≤ T j ω := le_min (sq_nonneg _) zero_le_one
  have hmT (j : ι) : Measurable (T j) := ((hm j).pow_const 2).min measurable_const
  have H := cross_clipped_row_moment μ z hm hind hi hvar d hd k hk
  have hJ (j : ι) : Integrable (fun ω => (1+∑ l ∈ Finset.univ.erase j, T l ω)^d) μ := by
    have hM : Measurable (fun ω => (1+∑ l ∈ Finset.univ.erase j, T l ω)^d) :=
      (measurable_const.add (Finset.measurable_sum _ fun l _ => hmT l)).pow_const _
    apply H.1.mono' hM.aestronglyMeasurable
    apply Filter.Eventually.of_forall
    intro ω
    have h0 : 0 ≤ 1+∑ l ∈ Finset.univ.erase j, T l ω := by linarith [Finset.sum_nonneg fun l (_ : l ∈ Finset.univ.erase j) => hT l ω]
    rw [Real.norm_of_nonneg (Real.rpow_nonneg h0 _)]
    exact Real.rpow_le_rpow h0 (add_le_add_right
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) (fun l _ _ => hT l ω)) 1) hd.le
  have hJ' (j : ι) : (∫ ω, (1+∑ l ∈ Finset.univ.erase j,T l ω)^d ∂μ) ≤ C := by
    refine (integral_mono_ae (hJ j) H.1 (Filter.Eventually.of_forall fun ω => ?_)).trans H.2
    exact Real.rpow_le_rpow (by linarith [Finset.sum_nonneg fun l (_ : l ∈ Finset.univ.erase j) => hT l ω])
      (add_le_add_right (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) (fun l _ _ => hT l ω)) 1) hd.le
  have hindW (j : ι) : IndepFun (fun ω => |W j ω|^r)
      (fun ω => (1+∑ l ∈ Finset.univ.erase j,T l ω)^d) μ :=
    cross_leave_one_out_independent μ z hm hind f (fun _ x => min (x^2) 1)
      hf (fun _ => (measurable_id.pow_const 2).min measurable_const) j r d
  exact cross_heavy_integral μ W T hs hsr (show 0 ≤ C by dsimp [C]; positivity)
    (fun j => (hf j).comp (hm j)) hT
    (fun j ω h => min_eq_right (hcut j (z j ω) h)) hW hJ hJ' hindW

#print axioms cross_heavy_row_complete
end
end APSS
