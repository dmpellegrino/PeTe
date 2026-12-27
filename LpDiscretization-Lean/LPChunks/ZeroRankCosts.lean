import Mathlib

open Finset

namespace PTCost

variable {ι V : Type*} [AddCommGroup V] [Module ℝ V] [Module.Finite ℝ V]

/-- Linear dependence on labels, including when two labels have identical costs. -/
theorem cost_relation (S : Finset ι) (c : ι → V)
    (h : Module.finrank ℝ V < S.card) :
    ∃ d : ι → ℝ, ∑ i ∈ S, d i • c i = 0 ∧ ∃ i ∈ S, 0 < d i := by
  classical
  have hn : ¬ LinearIndependent ℝ (fun i : S => c i) := by
    intro H
    have hh := H.fintype_card_le_finrank
    rw [Fintype.card_coe] at hh
    exact not_le.mpr h hh
  obtain ⟨g,hg,i,hi⟩ := Fintype.not_linearIndependent_iff.mp hn
  let d : ι → ℝ := Subtype.val.extend g 0
  have he (j : S) : d j = g j := Subtype.val_injective.extend_apply _ _ _
  have hs : ∑ j ∈ S, d j • c j = 0 := by
    rw [← Finset.sum_finset_coe]
    simp_rw [he]
    exact hg
  rcases lt_or_gt_of_ne hi with hneg|hpos
  · exact ⟨fun j => -d j, by simp [Finset.sum_neg_distrib, hs], i, i.property,
      by change 0 < -d i; rw [he]; exact neg_pos.mpr hneg⟩
  · exact ⟨d,hs,i,i.property,by rw [he]; exact hpos⟩

/-- Conic Carathéodory on the original labels. The argument erases a
coefficient at each step and does not require a nonzero cost sum. -/
theorem reduce_cost_support (c : ι → V) (S : Finset ι) (w : ι → ℝ)
    (hw : ∀ i ∈ S, 0 ≤ w i) :
    ∃ T : Finset ι, T ⊆ S ∧ T.card ≤ Module.finrank ℝ V ∧
      ∃ u : ι → ℝ, (∀ i ∈ T, 0 ≤ u i) ∧ ∑ i ∈ T, u i • c i = ∑ i ∈ S, w i • c i := by
  classical
  induction S using Finset.strongInductionOn generalizing w with
  | _ S ih =>
    by_cases h : S.card ≤ Module.finrank ℝ V
    · exact ⟨S,Subset.rfl,h,w,hw,rfl⟩
    obtain ⟨d,hd,k,hk,hdk⟩ := cost_relation S c (lt_of_not_ge h)
    obtain ⟨j,hj,hmin⟩ := Finset.exists_min_image (S.filter (fun i => 0 < d i))
      (fun i => w i / d i) ⟨k,mem_filter.mpr ⟨hk,hdk⟩⟩
    obtain ⟨hjS,hdj⟩ := mem_filter.mp hj
    let t := w j / d j
    have ht : 0 ≤ t := div_nonneg (hw j hjS) hdj.le
    let v := fun i => w i - t * d i
    have hv : ∀ i ∈ S, 0 ≤ v i := by
      intro i hi
      apply sub_nonneg.mpr
      by_cases hp : 0 < d i
      · exact (le_div_iff₀ hp).mp (hmin i (mem_filter.mpr ⟨hi,hp⟩))
      · exact (mul_nonpos_of_nonneg_of_nonpos ht (le_of_not_gt hp)).trans (hw i hi)
    have hvj : v j = 0 := by
      simp [v,t,div_mul_cancel₀ _ hdj.ne']
    obtain ⟨T,hT,hcard,u,hu,he⟩ := ih (S.erase j) (erase_ssubset hjS) v
      (fun i hi => hv i (mem_of_mem_erase hi))
    refine ⟨T,hT.trans (erase_subset _ _),hcard,u,hu,he.trans ?_⟩
    calc
      _ = ∑ i ∈ S, v i • c i := by
        simpa only [hvj,zero_smul,add_zero] using
          sum_erase_add _ (fun i => v i • c i) hjS
      _ = _ := by
        simp only [v,sub_smul,mul_smul,Finset.sum_sub_distrib,← Finset.smul_sum,hd,
          smul_zero,sub_zero]

theorem zero_rank_costs [Fintype ι] (c : ι → V) :
    ∃ w : ι → ℝ, (∀ i, 0 ≤ w i) ∧
      (univ.filter (fun i => w i ≠ 0)).card ≤ Module.finrank ℝ V ∧
      ∑ i, w i • c i = ∑ i, c i := by
  classical
  obtain ⟨T,_,hT,u,hu,he⟩ := reduce_cost_support c univ (fun _ => 1) (by simp)
  refine ⟨fun i => if i ∈ T then u i else 0, ?_, ?_, ?_⟩
  · intro i
    by_cases h : i ∈ T
    · simpa [h] using hu i h
    · simp [h]
  · apply le_trans _ hT
    apply card_le_card
    intro i hi
    simp at hi
    exact hi.1
  · simp only [ite_smul,zero_smul,← sum_filter,filter_mem_eq_inter,univ_inter,he,one_smul]

#print axioms cost_relation
#print axioms reduce_cost_support
#print axioms zero_rank_costs

end PTCost

