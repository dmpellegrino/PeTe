import APSS_TheoremBWeakMaxLower

open MeasureTheory ProbabilityTheory GaussianMeasure Set
open scoped BigOperators NNReal
namespace APSS
noncomputable section
set_option maxHeartbeats 500000

/-- Rearrangement lower bound for an arbitrary positive envelope of weighted
independent Gaussian moduli. Zero weights need not have standard Gaussian law. -/
theorem gaussian_weighted_rank_lower {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {n : ℕ} (b : Fin n → ℝ)
    (hb : ∀ j, 0 ≤ b j) (g : Fin n → Ω → ℝ) (hg : ∀ j, Measurable (g j))
    (hind : iIndepFun g μ) (hlaw : ∀ j, 0 < b j → μ.map (g j) = gaussianReal 0 1)
    (F : Ω → ℝ) (hFi : Integrable F μ) (hF0 : ∀ z, 0 ≤ F z)
    (hdom : ∀ j z, b j * |g j z| ≤ F z) :
    gaussianMaxLowerConstant*weakRankValue b ≤ ∫ z, F z ∂μ := by
  have hI : 0 ≤ ∫ z, F z ∂μ := integral_nonneg hF0
  have hc := gaussianMaxLowerConstant_pos
  by_cases hn : n = 0
  · subst n
    unfold weakRankValue
    simp [Set.range_eq_empty] 
    exact hI
  have hTest (k : Fin n) : gaussianMaxLowerConstant*
      (gridMagnitude b k.val * Real.sqrt (Real.log ((k.val:ℝ)+2))) ≤ ∫ z, F z ∂μ := by
    let B := gridMagnitude b k.val
    have hB0 : 0 ≤ B := gridMagnitude_nonneg b k.val
    by_cases hB : B=0
    · change gaussianMaxLowerConstant*(B*_) ≤ _
      rw [hB,zero_mul,mul_zero]
      exact hI
    have hBp : 0 < B := lt_of_le_of_ne hB0 (Ne.symm hB)
    let S := gridHeadSupport b (k.val+1)
    have hSc : S.card = k.val+1 := by rw [gridHeadSupport_card,min_eq_left (by omega)]
    have hS : S.Nonempty := Finset.card_pos.mp (by omega)
    have hHead (j : Fin n) (hj : j ∈ S) : B ≤ b j := by
      have hj' : ((gridSort b).symm j).val < k.val+1 := by simpa [S,gridHeadSupport] using hj
      have H := gridMagnitude_antitone b (show ((gridSort b).symm j).val ≤ k.val by omega)
      rw [gridMagnitude_at_rank,abs_of_nonneg (hb j)] at H
      exact H
    have H := gaussian_independent_max_lower μ S hS g hg hind
      (fun j hj=>hlaw j (hBp.trans_le (hHead j hj))) (fun z=>F z/B)
      (hFi.div_const B) (fun z=>div_nonneg (hF0 z) hB0)
      (fun j hj z=>(le_div_iff₀ hBp).mpr
        (by calc
          |g j z| * B = B * |g j z| := mul_comm _ _
          _ ≤ b j * |g j z| := mul_le_mul_of_nonneg_right (hHead j hj) (abs_nonneg _)
          _ ≤ F z := hdom j z))
    rw [hSc,Nat.cast_add,Nat.cast_one,show (k.val:ℝ)+1+1=(k.val:ℝ)+2 by ring,
      integral_div] at H
    have HH := (le_div_iff₀ hBp).mp H
    change gaussianMaxLowerConstant*(B*_) ≤ _
    simpa only [mul_left_comm,mul_assoc,mul_comm] using HH
  rw [mul_comm]
  apply (le_div_iff₀ hc).mp
  unfold weakRankValue
  apply csSup_le
  · exact ⟨_,Set.mem_range_self ⟨0, Nat.pos_of_ne_zero hn⟩⟩
  · rintro _ ⟨k,rfl⟩
    apply (le_div_iff₀ hc).mpr
    simpa [mul_comm] using hTest k

#print axioms gaussian_weighted_rank_lower
end
end APSS
