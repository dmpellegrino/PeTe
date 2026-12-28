import APSS_SectionRankedRearrangement
open Set Filter MeasureTheory ProbabilityTheory GaussianMeasure
open scoped BigOperators ENNReal Topology
namespace APSS
noncomputable section
set_option maxHeartbeats 1500000

/-- The manuscript's real infinite-column sequence condition, including
summability of each column, its null limit, and the logarithmic rank bound. -/
def rankedColumnNullCondition (A : ℕ → ℕ → ℝ) (s : ℝ) : Prop :=
  let b : ℕ → ℝ := fun j => (∑' i, |A i j|^s)^(1/s)
  (∀ j, Summable (fun i => |A i j|^s)) ∧
  Tendsto b atTop (𝓝 0) ∧
  ∃ C : ℝ, ∀ r : ℕ,
    (infiniteOrderStatistic (fun j => ENNReal.ofReal (b j)) r).toReal *
      Real.sqrt (Real.log ((r:ℝ)+2)) ≤ C

theorem rankedColumnNullCondition_iff (A : ℕ → ℕ → ℝ) {s : ℝ} (hs : 0 < s) :
    infiniteRankedColumnValue A s < ⊤ ↔ rankedColumnNullCondition A s := by
  let b : ℕ → ℝ := fun j => (∑' i, |A i j|^s)^(1/s)
  have hb (j : ℕ) : 0 ≤ b j := by dsimp [b]; positivity
  constructor
  · intro h
    let C := (infiniteRankedColumnValue A s).toReal
    have hC : 0 ≤ C := ENNReal.toReal_nonneg
    have hc : infiniteRankedColumnCriterion A s C := (infiniteRankedColumnValue_le_iff A s C).mp
      (by rw [ENNReal.ofReal_toReal h.ne])
    have he (j : ℕ) : (infiniteColumnNorm A s j).toReal = b j := (infiniteRankedColumn_summable A hs hc j).2
    have hE : infiniteColumnNorm A s = fun j => ENNReal.ofReal (b j) := by
      funext j
      rw [← he,ENNReal.ofReal_toReal (infiniteRankedColumn_finite A hc j).ne]
    obtain ⟨_,_,hL⟩ := infiniteRankedColumn_real_rearrangement A hC hc
    have hN := infiniteRankedColumn_tendsto_zero A hC hc
    simp_rw [he] at hN
    refine ⟨fun j => (infiniteRankedColumn_summable A hs hc j).1,hN,C,?_⟩
    intro r
    apply (ENNReal.ofReal_le_ofReal_iff hC).mp
    rw [← hE,ENNReal.ofReal_toReal h.ne,hL]
    exact le_iSup (fun r : ℕ => ENNReal.ofReal ((infiniteOrderStatistic (infiniteColumnNorm A s) r).toReal * Real.sqrt (Real.log ((r:ℝ)+2)))) r
  · rintro ⟨hsum,hnull,C,hC⟩
    have hE : infiniteColumnNorm A s = fun j => ENNReal.ofReal (b j) := by
      funext j
      rw [infiniteColumnNorm_eq_tsum A hs,← ENNReal.ofReal_tsum_of_nonneg
        (fun i => Real.rpow_nonneg (abs_nonneg _) _) (hsum j),
        ← ENNReal.ofReal_rpow_of_nonneg (tsum_nonneg fun i => Real.rpow_nonneg (abs_nonneg _) _) (one_div_nonneg.mpr hs.le)]
    obtain ⟨N,hN⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.mp hnull) 1 (by norm_num))
    let M := 1+∑ j ∈ Finset.range N, b j
    have hM (j : ℕ) : b j ≤ M := by
      by_cases hj : j<N
      · have H := Finset.single_le_sum (f := b) (fun i _ => hb i) (Finset.mem_range.mpr hj)
        dsimp [M]
        linarith
      · have H := hN j (Nat.le_of_not_gt hj)
        rw [Real.dist_eq,sub_zero,abs_of_nonneg (hb j)] at H
        dsimp [M]
        have HS : 0 ≤ ∑ i ∈ Finset.range N, b i := Finset.sum_nonneg (fun i _ => hb i)
        linarith
    have hR (r : ℕ) : infiniteOrderStatistic (fun j => ENNReal.ofReal (b j)) r ≠ ⊤ := by
      have H : infiniteOrderStatistic (fun j => ENNReal.ofReal (b j)) r ≤ ENNReal.ofReal M := by
        apply iSup_le
        intro J
        have hJ : J.val.Nonempty := Finset.card_pos.mp (by rw [J.property]; omega)
        obtain ⟨j,hj⟩ := hJ
        exact (Finset.inf'_le _ hj).trans (ENNReal.ofReal_le_ofReal (hM j))
      exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top H
    have hCt : ENNReal.ofReal C < ⊤ := ENNReal.ofReal_lt_top
    apply lt_of_le_of_lt _ hCt
    rw [infiniteOrderStatistic_ranked,hE]
    apply iSup_le
    intro r
    rw [← ENNReal.ofReal_toReal (hR r),← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
    exact ENNReal.ofReal_le_ofReal (hC r)

/-- The exact subquadratic theorem in terms of actual infinite coordinate operators
and the real decreasing column sequence, rather than finite section constants. -/
theorem theoremC_subquadratic_actual_iff {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (A : ℕ → ℕ → ℝ)
    (g : ℕ → ℕ → Ω → ℝ) (hg : ∀ i j, Measurable (g i j))
    (hind : iIndepFun (fun ij : ℕ×ℕ => g ij.1 ij.2) μ)
    (hlaw : ∀ i j, μ.map (g i j) = gaussianReal 0 1)
    {p q : ℝ} (hp : 1 < p) (hpq : p ≤ q) (hq2 : q < 2) :
    (∀ᵐ ω ∂μ, ∃ S : ℝ, 0 ≤ S ∧ infiniteMatrixBound (fun i j => A i j*g i j ω) p q S) ↔
    (∃ S : ℝ, 0 ≤ S ∧ infiniteMatrixBound (fun i j => (A i j)^2) (p/2) (q/2) S) ∧
    (∃ S : ℝ, 0 ≤ S ∧ infiniteMatrixBound (fun j i => (A i j)^2) ((q/(q-1))/2) ((p/(p-1))/2) S) ∧
    rankedColumnNullCondition A (2*q/(2-q)) := by
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  have hq1 : 1 < q := hp.trans_le hpq
  have He (ω : Ω) := infiniteSectionNorm_finite_iff (fun i j => A i j*g i j ω) hp0 hq0
  simp_rw [← He]
  rw [sectionRanked_subquadratic_iff μ A g hg hind hlaw hp hpq hq2,
      infiniteSectionNorm_finite_iff _ (by positivity) (by positivity),
      infiniteSectionNorm_finite_iff _ (by positivity) (by positivity),
      rankedColumnNullCondition_iff A (by positivity)]

/-- The exact superquadratic theorem, obtained by conjugate transposition. -/
theorem theoremC_superquadratic_actual_iff {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (A : ℕ → ℕ → ℝ)
    (g : ℕ → ℕ → Ω → ℝ) (hg : ∀ i j, Measurable (g i j))
    (hind : iIndepFun (fun ij : ℕ×ℕ => g ij.1 ij.2) μ)
    (hlaw : ∀ i j, μ.map (g i j) = gaussianReal 0 1)
    {p q : ℝ} (hp : 2 < p) (hpq : p ≤ q) :
    (∀ᵐ ω ∂μ, ∃ S : ℝ, 0 ≤ S ∧ infiniteMatrixBound (fun i j => A i j*g i j ω) p q S) ↔
    (∃ S : ℝ, 0 ≤ S ∧ infiniteMatrixBound (fun i j => (A i j)^2) (p/2) (q/2) S) ∧
    (∃ S : ℝ, 0 ≤ S ∧ infiniteMatrixBound (fun j i => (A i j)^2) ((q/(q-1))/2) ((p/(p-1))/2) S) ∧
    rankedColumnNullCondition (fun j i => A i j) (2*p/(p-2)) := by
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  have hp1 : 1 < p := by linarith
  have hq1 : 1 < q := hp1.trans_le hpq
  have He (ω : Ω) := infiniteSectionNorm_finite_iff (fun i j => A i j*g i j ω) hp0 hq0
  simp_rw [← He]
  rw [sectionRanked_superquadratic_iff μ A g hg hind hlaw hp hpq,
      infiniteSectionNorm_finite_iff _ (by positivity) (by positivity),
      infiniteSectionNorm_finite_iff _ (by positivity) (by positivity),
      rankedColumnNullCondition_iff _ (by positivity)]

#print axioms rankedColumnNullCondition_iff
#print axioms theoremC_subquadratic_actual_iff
#print axioms theoremC_superquadratic_actual_iff
end
end APSS
