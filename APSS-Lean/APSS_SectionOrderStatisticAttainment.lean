import APSS_SectionRankedRearrangement
open Set Filter MeasureTheory
open scoped BigOperators ENNReal Topology
namespace APSS
noncomputable section
set_option maxHeartbeats 1500000

/-- A bounded null sequence really has each order statistic as an attained
minimum of r+1 entries, not merely as an abstract supremum. -/
theorem infiniteOrderStatistic_attains (b : ℕ → ℝ≥0∞) (r : ℕ)
    (hfin : ∀ j, b j < ⊤)
    (hsmall : ∀ δ : ℝ, 0 < δ → {j | δ ≤ (b j).toReal}.Finite)
    (hR : infiniteOrderStatistic b r < ⊤) :
    ∃ J : Finset ℕ, J.card=r+1 ∧
      ∃ j ∈ J, b j = infiniteOrderStatistic b r ∧ ∀ i ∈ J, b j ≤ b i := by
  classical
  let R := infiniteOrderStatistic b r
  have hRE : ENNReal.ofReal R.toReal = R := ENNReal.ofReal_toReal hR.ne
  by_cases hzero : R=0
  · let J := Finset.range (r+1)
    have hJ : J.Nonempty := Finset.card_pos.mp (by simp [J])
    obtain ⟨j,hj,he⟩ := Finset.exists_mem_eq_inf' hJ b
    have hL : J.inf' hJ b ≤ R := le_iSup_of_le ⟨J,by simp [J]⟩ le_rfl
    refine ⟨J,by simp [J],j,hj,?_,?_⟩
    · rw [← he]
      exact le_antisymm hL (by change R ≤ _; rw [hzero]; exact bot_le)
    · intro i hi
      rw [← he]
      exact Finset.inf'_le b hi
  · let δ := R.toReal/2
    have hδ : 0 < δ := div_pos (ENNReal.toReal_pos hzero hR.ne) (by norm_num)
    have hδR : ENNReal.ofReal δ < R := by
      rw [← hRE]
      apply (ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_pos hzero hR.ne)).mpr
      dsimp [δ]
      linarith [ENNReal.toReal_pos hzero hR.ne]
    let F := (hsmall δ hδ).toFinset
    let P := F.powersetCard (r+1)
    have hP (J : Finset ℕ) (hJ : J.card=r+1)
        (h : ENNReal.ofReal δ < J.inf' (Finset.card_pos.mp (by rw [hJ]; omega)) b) :
        J ∈ P := by
      apply Finset.mem_powersetCard.mpr
      refine ⟨?_,hJ⟩
      intro j hj
      have H := h.trans_le (Finset.inf'_le b hj)
      have H' : δ < (b j).toReal := by
        rw [← ENNReal.ofReal_toReal (hfin j).ne] at H
        exact (ENNReal.ofReal_lt_ofReal_iff'.mp H).1
      exact (hsmall δ hδ).mem_toFinset.mpr H'.le
    have hex : ∃ J : {J : Finset ℕ // J.card=r+1}, ENNReal.ofReal δ <
        J.val.inf' (Finset.card_pos.mp (by rw [J.property]; omega)) b := lt_iSup_iff.mp hδR
    obtain ⟨J₀,hJ₀⟩ := hex
    have hP₀ := hP J₀.val J₀.property hJ₀
    have hPN : P.Nonempty := ⟨J₀.val,hP₀⟩
    let f : Finset ℕ → ℝ≥0∞ := fun J => if hJ : J.Nonempty then J.inf' hJ b else 0
    obtain ⟨K,hK,hKmax⟩ := Finset.exists_mem_eq_sup' hPN f
    obtain ⟨hKF,hKC⟩ := Finset.mem_powersetCard.mp hK
    have hKN : K.Nonempty := Finset.card_pos.mp (by rw [hKC]; omega)
    have hKδ : ENNReal.ofReal δ < K.inf' hKN b := by
      have hJ₀N : J₀.val.Nonempty := Finset.card_pos.mp (by rw [J₀.property]; omega)
      have H := (Finset.le_sup' f hP₀).trans_eq hKmax
      have H' : J₀.val.inf' hJ₀N b ≤ K.inf' hKN b := by
        simpa [f,hJ₀N,hKN] using H
      exact hJ₀.trans_le H'
    have hKR : R = K.inf' hKN b := by
      apply le_antisymm
      · apply iSup_le
        intro J
        by_cases h : ENNReal.ofReal δ < J.val.inf' (Finset.card_pos.mp (by rw [J.property]; omega)) b
        · have hJP := hP J.val J.property h
          have hJN : J.val.Nonempty := Finset.card_pos.mp (by rw [J.property]; omega)
          simpa [f,hJN,hKN] using (Finset.le_sup' f hJP).trans_eq hKmax
        · exact (le_of_not_gt h).trans hKδ.le
      · exact le_iSup_of_le ⟨K,hKC⟩ le_rfl
    obtain ⟨j,hj,hmin⟩ := Finset.exists_mem_eq_inf' hKN b
    refine ⟨K,hKC,j,hj,hmin.symm.trans hKR.symm,?_⟩
    intro i hi
    exact hmin.symm.trans_le (Finset.inf'_le b hi)

#print axioms infiniteOrderStatistic_attains
end
end APSS
