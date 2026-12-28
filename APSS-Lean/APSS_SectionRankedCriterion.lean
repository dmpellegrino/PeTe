import APSS_SectionRankedColumns

open Set Filter MeasureTheory
open scoped BigOperators ENNReal Topology
namespace APSS
noncomputable section
set_option maxHeartbeats 1500000

/-- Full column norms are precisely the extended ℓ_s norms. -/
theorem infiniteColumnNorm_eq_tsum (A : ℕ → ℕ → ℝ) {s : ℝ} (hs : 0 < s) (j : ℕ) :
    infiniteColumnNorm A s j = (∑' i : ℕ, ENNReal.ofReal (|A i j|^s))^(1/s) := by
  unfold infiniteColumnNorm
  rw [ENNReal.tsum_eq_iSup_nat]
  have H := (ENNReal.orderIsoRpow (1/s) (one_div_pos.mpr hs)).map_iSup
    (fun N => ∑ i ∈ Finset.range N, ENNReal.ofReal (|A i j|^s))
  change (⨆ N, ∑ i ∈ Finset.range N, ENNReal.ofReal (|A i j|^s))^(1/s) =
    ⨆ N, (∑ i ∈ Finset.range N, ENNReal.ofReal (|A i j|^s))^(1/s) at H
  rw [H]
  apply iSup_congr
  intro N
  unfold sectionColumnNorm
  rw [Fin.sum_univ_eq_sum_range (fun i => |A i j|^s) N,
    ← ENNReal.ofReal_rpow_of_nonneg (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (abs_nonneg _) _) (one_div_nonneg.mpr hs.le),
    ENNReal.ofReal_sum_of_nonneg (fun i _ => Real.rpow_nonneg (abs_nonneg _) _)]

/-- The exact rank functional in its finite-subset form. -/
def infiniteRankedColumnValue (A : ℕ → ℕ → ℝ) (s : ℝ) : ℝ≥0∞ :=
  ⨆ J : {J : Finset ℕ // J.Nonempty},
    J.val.inf' J.property (fun j => infiniteColumnNorm A s j *
      ENNReal.ofReal (Real.sqrt (Real.log ((J.val.card:ℝ)+1))))

theorem infiniteRankedColumnValue_le_iff (A : ℕ → ℕ → ℝ) (s C : ℝ) :
    infiniteRankedColumnValue A s ≤ ENNReal.ofReal C ↔ infiniteRankedColumnCriterion A s C := by
  unfold infiniteRankedColumnValue infiniteRankedColumnCriterion
  rw [iSup_le_iff]
  constructor
  · intro h J hJ
    exact (Finset.inf'_le_iff hJ).mp (h ⟨J,hJ⟩)
  · intro h J
    obtain ⟨j,hj,hb⟩ := h J.val J.property
    exact (Finset.inf'_le _ hj).trans hb

/-- Equality of the infinite rank functional and the supremum of its finite
square-section counterparts, with infinity allowed. -/
theorem infiniteRankedColumnValue_eq_sections (A : ℕ → ℕ → ℝ) {s : ℝ} (hs : 0 < s) :
    (⨆ N : ℕ, ENNReal.ofReal (weakRankValue (fun j : Fin N => sectionColumnNorm A s N j))) =
      infiniteRankedColumnValue A s := by
  let F := ⨆ N : ℕ, ENNReal.ofReal (weakRankValue (fun j : Fin N => sectionColumnNorm A s N j))
  let G := infiniteRankedColumnValue A s
  have H (C : ℝ) (hC : 0 ≤ C) : F ≤ ENNReal.ofReal C ↔ G ≤ ENNReal.ofReal C := by
    dsimp [F,G]
    rw [infiniteRankedColumnValue_le_iff,← sectionRank_infinite_iff A hs hC,iSup_le_iff]
    exact forall_congr' fun _ => ENNReal.ofReal_le_ofReal_iff hC
  change F = G
  apply le_antisymm
  · by_cases h : G = ⊤
    · exact h ▸ le_top
    · exact ((H G.toReal ENNReal.toReal_nonneg).mpr (by rw [ENNReal.ofReal_toReal h])).trans_eq
        (ENNReal.ofReal_toReal h)
  · by_cases h : F = ⊤
    · exact h ▸ le_top
    · exact ((H F.toReal ENNReal.toReal_nonneg).mp (by rw [ENNReal.ofReal_toReal h])).trans_eq
        (ENNReal.ofReal_toReal h)

/-- A finite weak ranked bound forces each individual column to be summable. -/
theorem infiniteRankedColumn_finite (A : ℕ → ℕ → ℝ) {s C : ℝ}
    (h : infiniteRankedColumnCriterion A s C) (j : ℕ) : infiniteColumnNorm A s j < ⊤ := by
  obtain ⟨i,hi,H⟩ := h {j} (Finset.singleton_nonempty j)
  have E : i=j := Finset.mem_singleton.mp hi
  subst i
  have hpos : 0 < Real.sqrt (Real.log 2) := Real.sqrt_pos.mpr (Real.log_pos (by norm_num))
  by_contra! htop
  rw [top_le_iff.mp htop] at H
  rw [Finset.card_singleton,Nat.cast_one,show (1:ℝ)+1=2 by norm_num] at H
  rw [ENNReal.top_mul (ne_of_gt (ENNReal.ofReal_pos.mpr hpos))] at H
  exact (not_le_of_gt ENNReal.ofReal_lt_top) H

theorem infiniteRankedColumn_summable (A : ℕ → ℕ → ℝ) {s C : ℝ} (hs : 0 < s)
    (h : infiniteRankedColumnCriterion A s C) (j : ℕ) :
    Summable (fun i : ℕ => |A i j|^s) ∧
      (infiniteColumnNorm A s j).toReal = (∑' i, |A i j|^s)^(1/s) := by
  have hf := infiniteRankedColumn_finite A h j
  rw [infiniteColumnNorm_eq_tsum A hs j] at hf
  have hsum : (∑' i : ℕ, ENNReal.ofReal (|A i j|^s)) ≠ ⊤ := by
    intro htop
    rw [htop,ENNReal.top_rpow_of_pos (one_div_pos.mpr hs)] at hf
    exact lt_irrefl _ hf
  have hsreal := ENNReal.summable_toReal hsum
  have hE := ENNReal.tsum_toReal_eq (f := fun i : ℕ => ENNReal.ofReal (|A i j|^s))
    (fun i => ENNReal.ofReal_ne_top)
  simp_rw [ENNReal.toReal_ofReal (Real.rpow_nonneg (abs_nonneg _) _)] at hsreal hE
  refine ⟨hsreal,?_⟩
  rw [infiniteColumnNorm_eq_tsum A hs j,← ENNReal.toReal_rpow,hE]

/-- A finite weak ranked bound gives only finitely many full column norms
above every strictly positive threshold, as in the proof of Theorem C. -/
theorem infiniteRankedColumn_above_finite (A : ℕ → ℕ → ℝ) {s C : ℝ} (hC : 0 ≤ C)
    (h : infiniteRankedColumnCriterion A s C) {δ : ℝ} (hδ : 0 < δ) :
    {j : ℕ | δ ≤ (infiniteColumnNorm A s j).toReal}.Finite := by
  by_contra! H
  obtain ⟨k,hk⟩ := exists_nat_gt (Real.exp ((C/δ)^2))
  obtain ⟨J,hJ,hcard⟩ := H.exists_subset_card_eq (k+1)
  have hJ' : J.Nonempty := Finset.card_pos.mp (by rw [hcard]; omega)
  obtain ⟨j,hj,hbound⟩ := h J hJ'
  have hBj : δ ≤ (infiniteColumnNorm A s j).toReal := hJ hj
  have hfin := (infiniteRankedColumn_finite A h j).ne
  have hreal : (infiniteColumnNorm A s j).toReal*Real.sqrt (Real.log ((J.card:ℝ)+1)) ≤ C := by
    rw [← ENNReal.ofReal_toReal hfin,← ENNReal.ofReal_mul ENNReal.toReal_nonneg] at hbound
    exact (ENNReal.ofReal_le_ofReal_iff hC).mp hbound
  have hlog : (C/δ)^2 < Real.log ((J.card:ℝ)+1) := by
    apply (Real.lt_log_iff_exp_lt (by positivity)).mpr
    rw [hcard]
    push_cast
    linarith
  have hsqrt : C/δ < Real.sqrt (Real.log ((J.card:ℝ)+1)) := by
    apply (Real.lt_sqrt (div_nonneg hC hδ.le)).mpr
    exact hlog
  have HH := (mul_lt_mul_of_pos_left hsqrt hδ).trans_le
    ((mul_le_mul_of_nonneg_right hBj (Real.sqrt_nonneg _)).trans hreal)
  have E : δ*(C/δ)=C := by field_simp
  rw [E] at HH
  exact lt_irrefl _ HH

theorem infiniteRankedColumn_tendsto_zero (A : ℕ → ℕ → ℝ) {s C : ℝ} (hC : 0 ≤ C)
    (h : infiniteRankedColumnCriterion A s C) :
    Tendsto (fun j => (infiniteColumnNorm A s j).toReal) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact Filter.Eventually.of_forall (fun j => ha.trans_le ENNReal.toReal_nonneg)
  · intro b hb
    have H := infiniteRankedColumn_above_finite A hC h hb
    obtain ⟨N,hN⟩ := H.bddAbove
    apply Filter.eventually_atTop.mpr
    refine ⟨N+1,?_⟩
    intro j hj
    by_contra! hj'
    have H' : j ≤ N := hN hj'
    omega

#print axioms infiniteColumnNorm_eq_tsum
#print axioms infiniteRankedColumnValue_le_iff
#print axioms infiniteRankedColumnValue_eq_sections
#print axioms infiniteRankedColumn_finite
#print axioms infiniteRankedColumn_summable
#print axioms infiniteRankedColumn_above_finite
#print axioms infiniteRankedColumn_tendsto_zero
end
end APSS
