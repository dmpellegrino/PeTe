import APSS_SectionRankedCharacterization
open Set Filter MeasureTheory ProbabilityTheory GaussianMeasure
open scoped BigOperators ENNReal Topology
namespace APSS
noncomputable section
set_option maxHeartbeats 1500000

/-- Decreasing rearrangement indexed starting at zero, defined for all extended
nonnegative sequences by the exact finite subset order statistic. -/
def infiniteOrderStatistic (b : ℕ → ℝ≥0∞) (r : ℕ) : ℝ≥0∞ :=
  ⨆ J : {J : Finset ℕ // J.card = r+1},
    J.val.inf' (Finset.card_pos.mp (by rw [J.property]; omega)) b

theorem infiniteOrderStatistic_antitone (b : ℕ → ℝ≥0∞) :
    Antitone (infiniteOrderStatistic b) := by
  intro r s hrs
  unfold infiniteOrderStatistic
  apply iSup_le
  intro J
  have hcard : r+1 ≤ J.val.card := by rw [J.property]; omega
  obtain ⟨K,hK,hcardK⟩ := Finset.exists_subset_card_eq hcard
  have hneK : K.Nonempty := Finset.card_pos.mp (by rw [hcardK]; omega)
  refine le_trans ?_ (le_iSup (fun I : {I : Finset ℕ // I.card=r+1} =>
    I.val.inf' (Finset.card_pos.mp (by rw [I.property]; omega)) b) ⟨K,hcardK⟩)
  apply Finset.le_inf'
  intro j hj
  exact Finset.inf'_le b (hK hj)

theorem infiniteOrderStatistic_zero (b : ℕ → ℝ≥0∞) :
    infiniteOrderStatistic b 0 = ⨆ j, b j := by
  unfold infiniteOrderStatistic
  apply le_antisymm
  · apply iSup_le
    intro J
    have hne : J.val.Nonempty := Finset.card_pos.mp (by rw [J.property]; omega)
    obtain ⟨j,hj⟩ := hne
    exact (Finset.inf'_le b hj).trans (le_iSup b j)
  · apply iSup_le
    intro j
    simpa using (le_iSup (fun J : {J : Finset ℕ // J.card=0+1} =>
      J.val.inf' (Finset.card_pos.mp (by rw [J.property]; omega)) b)
      ⟨{j},by simp⟩)

theorem infiniteOrderStatistic_ranked (A : ℕ → ℕ → ℝ) (s : ℝ) :
    infiniteRankedColumnValue A s =
      ⨆ r : ℕ, infiniteOrderStatistic (infiniteColumnNorm A s) r *
        ENNReal.ofReal (Real.sqrt (Real.log ((r:ℝ)+2))) := by
  unfold infiniteRankedColumnValue infiniteOrderStatistic
  let b := infiniteColumnNorm A s
  let w := fun r : ℕ => ENNReal.ofReal (Real.sqrt (Real.log ((r:ℝ)+2)))
  have hmul (J : Finset ℕ) (hJ : J.Nonempty) (a : ℝ≥0∞) :
      J.inf' hJ (fun j => b j*a) = J.inf' hJ b * a := by
    apply le_antisymm
    · obtain ⟨j,hj,h⟩ := Finset.exists_mem_eq_inf' hJ b
      rw [h]
      exact Finset.inf'_le (fun j => b j*a) hj
    · apply Finset.le_inf'
      intro j hj
      exact mul_le_mul_right' (Finset.inf'_le b hj) a
  have he (J : Finset ℕ) (hJ : J.Nonempty) :
      ENNReal.ofReal (Real.sqrt (Real.log ((J.card:ℝ)+1))) = w (J.card-1) := by
    have hcard : 1 ≤ J.card := Finset.card_pos.mpr hJ
    dsimp [w]
    rw [Nat.cast_sub hcard]
    push_cast
    ring_nf
  apply le_antisymm
  · apply iSup_le
    intro J
    let r := J.val.card-1
    have hcard : J.val.card = r+1 := by dsimp [r]; have := Finset.card_pos.mpr J.property; omega
    rw [he J.val J.property,hmul]
    apply le_iSup_of_le r
    rw [ENNReal.iSup_mul]
    exact le_iSup_of_le ⟨J.val,hcard⟩ le_rfl
  · apply iSup_le
    intro r
    rw [ENNReal.iSup_mul]
    apply iSup_le
    intro J
    have hJ : J.val.Nonempty := Finset.card_pos.mp (by rw [J.property]; omega)
    apply le_iSup_of_le ⟨J.val,hJ⟩
    rw [hmul,he J.val hJ,J.property]
    simp [w,b]

/-- The real decreasing rearrangement vanishes at infinity whenever the source
sequence has only finitely many entries above any positive threshold. -/
theorem infiniteOrderStatistic_tendsto_zero (b : ℕ → ℝ≥0∞)
    (hfin : ∀ j, b j < ⊤)
    (hsmall : ∀ δ : ℝ, 0 < δ → {j | δ ≤ (b j).toReal}.Finite) :
    Tendsto (fun r => (infiniteOrderStatistic b r).toReal) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact Eventually.of_forall fun _ => ha.trans_le ENNReal.toReal_nonneg
  · intro δ hδ
    have hf := hsmall (δ/2) (by positivity)
    let F := hf.toFinset
    apply eventually_atTop.mpr
    refine ⟨F.card,?_⟩
    intro r hr
    have hbound : infiniteOrderStatistic b r ≤ ENNReal.ofReal (δ/2) := by
      apply iSup_le
      intro J
      have hex : ∃ j ∈ J.val, j ∉ F := by
        by_contra! h
        have hc := Finset.card_le_card h
        rw [J.property] at hc
        omega
      obtain ⟨j,hj,hn⟩ := hex
      refine (Finset.inf'_le b hj).trans ?_
      have hj' : (b j).toReal < δ/2 := by
        by_contra! hh
        exact hn (hf.mem_toFinset.mpr hh)
      rw [← ENNReal.ofReal_toReal (hfin j).ne]
      exact ENNReal.ofReal_le_ofReal hj'.le
    have hR : (infiniteOrderStatistic b r).toReal ≤ δ/2 := by
      refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound).trans_eq ?_
      exact ENNReal.toReal_ofReal (by positivity)
    linarith

/-- Exact weak rank value as a supremum of the weighted decreasing sequence. -/
theorem infiniteRankedColumn_real_rearrangement (A : ℕ → ℕ → ℝ) {s C : ℝ}
    (hC : 0 ≤ C) (h : infiniteRankedColumnCriterion A s C) :
    (∀ j, infiniteColumnNorm A s j < ⊤) ∧
    Tendsto (fun r => (infiniteOrderStatistic (infiniteColumnNorm A s) r).toReal) atTop (𝓝 0) ∧
    infiniteRankedColumnValue A s =
      ⨆ r : ℕ, ENNReal.ofReal ((infiniteOrderStatistic (infiniteColumnNorm A s) r).toReal *
        Real.sqrt (Real.log ((r:ℝ)+2))) := by
  have hfin := infiniteRankedColumn_finite A h
  refine ⟨hfin,infiniteOrderStatistic_tendsto_zero _ hfin (fun δ hδ => infiniteRankedColumn_above_finite A hC h hδ),?_⟩
  rw [infiniteOrderStatistic_ranked]
  apply iSup_congr
  intro r
  have hw : 0 < ENNReal.ofReal (Real.sqrt (Real.log ((r:ℝ)+2))) :=
    ENNReal.ofReal_pos.mpr (Real.sqrt_pos.mpr (Real.log_pos (by have H : 0 ≤ (r:ℝ) := Nat.cast_nonneg _; linarith)))
  have hL : infiniteOrderStatistic (infiniteColumnNorm A s) r *
     ENNReal.ofReal (Real.sqrt (Real.log ((r:ℝ)+2))) ≤ ENNReal.ofReal C := by
    have H := (infiniteRankedColumnValue_le_iff A s C).mpr h
    rw [infiniteOrderStatistic_ranked] at H
    exact (le_iSup _ r).trans H
  have hr : infiniteOrderStatistic (infiniteColumnNorm A s) r ≠ ⊤ := by
    intro ht
    rw [ht,ENNReal.top_mul hw.ne'] at hL
    exact ENNReal.ofReal_lt_top.not_ge hL
  rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,ENNReal.ofReal_toReal hr]

#print axioms infiniteOrderStatistic_antitone
#print axioms infiniteOrderStatistic_zero
#print axioms infiniteOrderStatistic_ranked
#print axioms infiniteOrderStatistic_tendsto_zero
#print axioms infiniteRankedColumn_real_rearrangement
end
end APSS
