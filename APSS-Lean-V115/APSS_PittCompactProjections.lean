import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Analysis.Normed.Operator.Basic

open Set Filter
open scoped ENNReal Topology BigOperators
namespace APSS
noncomputable section
set_option maxHeartbeats 1200000

abbrev SeqLp (p : ℝ≥0∞) := lp (fun _ : ℕ => ℝ) p

variable {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]

/-- Projection onto a finite set of coordinates. -/
def pittProj (p : ℝ≥0∞) [Fact (1 ≤ p)] (s : Finset ℕ) : SeqLp p →L[ℝ] SeqLp p :=
  ∑ j ∈ s, (lp.singleContinuousLinearMap ℝ (fun _ : ℕ => ℝ) p j).comp
    (lp.evalCLM ℝ (fun _ : ℕ => ℝ) p j)

theorem pittProj_eq_sum (s : Finset ℕ) (x : SeqLp p) :
    pittProj p s x = ∑ j ∈ s, lp.single p j (x j) := by
  simp only [pittProj, ContinuousLinearMap.sum_apply, ContinuousLinearMap.comp_apply,
    lp.singleContinuousLinearMap_apply]
  rfl

theorem pittProj_apply (s : Finset ℕ) (x : SeqLp p) (j : ℕ) :
    pittProj p s x j = if j ∈ s then x j else 0 := by
  rw [pittProj_eq_sum]
  simp only [lp.coeFn_sum, lp.coeFn_single, Finset.sum_apply, Finset.sum_pi_single]

theorem pittProj_norm_le (s : Finset ℕ) (x : SeqLp p) :
    ‖pittProj p s x‖ ≤ ‖x‖ := by
  apply lp.norm_mono (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  intro j
  rw [pittProj_apply]
  split <;> simp

/-- Tail projection. -/
def pittTail (p : ℝ≥0∞) [Fact (1 ≤ p)] (n : ℕ) : SeqLp p →L[ℝ] SeqLp p :=
  ContinuousLinearMap.id ℝ _ - pittProj p (Finset.range n)

theorem pittTail_apply (n : ℕ) (x : SeqLp p) (j : ℕ) :
    pittTail p n x j = if j < n then 0 else x j := by
  simp only [pittTail, ContinuousLinearMap.sub_apply, ContinuousLinearMap.id_apply, lp.coeFn_sub, Pi.sub_apply, pittProj_apply, Finset.mem_range]
  split <;> simp [*]

theorem pittTail_norm_le (n : ℕ) (x : SeqLp p) :
    ‖pittTail p n x‖ ≤ ‖x‖ := by
  apply lp.norm_mono (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  intro j
  rw [pittTail_apply]
  split <;> simp

theorem pittProj_tendsto (hp : p ≠ ⊤) (x : SeqLp p) :
    Tendsto (fun n => pittProj p (Finset.range n) x) atTop (𝓝 x) := by
  simpa only [pittProj_eq_sum] using (lp.hasSum_single hp x).tendsto_sum_nat

theorem pittTail_tendsto (hp : p ≠ ⊤) (x : SeqLp p) :
    Tendsto (fun n => pittTail p n x) atTop (𝓝 0) := by
  simpa only [pittTail, ContinuousLinearMap.sub_apply, ContinuousLinearMap.id_apply, sub_self]
    using (tendsto_const_nhds (x := x)).sub (pittProj_tendsto hp x)

theorem pittProj_compact (s : Finset ℕ) :
    IsCompactOperator (pittProj p s) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      rw [pittProj, Finset.sum_empty]
      exact (isCompactOperator_zero : IsCompactOperator (0 : SeqLp p → SeqLp p))
  | @insert j s hj ih =>
      have hc : IsCompactOperator (lp.singleContinuousLinearMap ℝ (fun _ : ℕ => ℝ) p j) := by
        exact (isCompactOperator_id (E := ℝ)).clm_comp _
      have h := hc.comp_clm (lp.evalCLM ℝ (fun _ : ℕ => ℝ) p j)
      rw [pittProj, Finset.sum_insert hj]
      exact h.add ih

/-- If all output tails are uniformly small on the unit ball, the map is compact. -/
theorem pitt_compact_of_uniform_tail (T : SeqLp p →L[ℝ] SeqLp q)
    (H : ∀ ε > 0, ∃ n : ℕ, ∀ x : SeqLp p, ‖x‖ ≤ 1 → ‖pittTail q n (T x)‖ ≤ ε) :
    IsCompactOperator T := by
  change T ∈ { f : SeqLp p →L[ℝ] SeqLp q | IsCompactOperator f }
  rw [← isClosed_setOf_isCompactOperator.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨n,hn⟩ := H (ε/2) (by positivity)
  refine ⟨(pittProj q (Finset.range n)).comp T, (pittProj_compact _).comp_clm T,?_⟩
  rw [dist_eq_norm]
  have hbound : ‖T - (pittProj q (Finset.range n)).comp T‖ ≤ ε/2 := by
    apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
    intro x hx
    simpa only [pittTail, ContinuousLinearMap.sub_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply] using hn x hx.le
  exact hbound.trans_lt (by linarith)

#print axioms pittProj_compact
#print axioms pitt_compact_of_uniform_tail
end
end APSS
