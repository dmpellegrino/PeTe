import APSS_TheoremACrossClipped

open Set MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
namespace APSS
noncomputable section
set_option maxHeartbeats 1600000

/-- Deterministic leave-one-out estimate for the heavy row in V68. -/
theorem cross_heavy_leave_one_out {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W T : ι → ℝ) (hT : ∀ j, 0 ≤ T j) (hheavy : ∀ j, W j ≠ 0 → T j=1)
    {s r : ℝ} (hs : 0 < s) (hsr : s < r) :
    (∑ j, |W j|^s)^(r/s) ≤
      ∑ j, |W j|^r*(1+∑ k ∈ Finset.univ.erase j, T k)^(r/s-1) := by
  let J : Finset ι := Finset.univ.filter (fun j => W j ≠ 0)
  have hr : 0 < r := hs.trans hsr
  have hρ : 1 < r/s := (lt_div_iff₀ hs).2 (by simpa using hsr)
  have hJ (j : ι) (hj : j ∈ J) : T j=1 := hheavy j (Finset.mem_filter.mp hj).2
  have hsize : (J.card:ℝ) ≤ ∑ j, T j := by
    calc
      _ = ∑ j ∈ J, (1:ℝ) := by simp
      _ = ∑ j ∈ J, T j := Finset.sum_congr rfl (fun j hj => (hJ j hj).symm)
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun j _ _ => hT j)
  have hsupp : ∑ j ∈ J, |W j|^s = ∑ j, |W j|^s := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro j _ hj
    have he : W j=0 := by simpa [J] using hj
    simp [he,Real.zero_rpow hs.ne']
  have hsupp' : ∑ j ∈ J, |W j|^r = ∑ j, |W j|^r := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro j _ hj
    have he : W j=0 := by simpa [J] using hj
    simp [he,Real.zero_rpow hr.ne']
  have H := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg
    (s := J) (f := fun j => |W j|^s) hρ.le (fun j _ => Real.rpow_nonneg (abs_nonneg _) _)
  simp_rw [← Real.rpow_mul (abs_nonneg _),show s*(r/s)=r by field_simp] at H
  rw [hsupp,hsupp'] at H
  refine H.trans ?_
  calc
    _ ≤ (∑ j, T j)^(r/s-1)*(∑ j, |W j|^r) :=
      mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity) hsize (by linarith)) (by positivity)
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : W j=0
      · simp [hj,Real.zero_rpow hr.ne']
      · rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j),hheavy j hj,add_comm, mul_comm]

#print axioms cross_heavy_leave_one_out
end
end APSS
