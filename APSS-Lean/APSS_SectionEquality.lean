module
public import APSS_InfiniteSections
public import APSS_MatrixSupremaMoments
public section
open Set MeasureTheory Filter
open scoped BigOperators ENNReal Topology
namespace APSS
set_option maxHeartbeats 1000000

def sectionExtension {n : ℕ} (x : Fin n → ℝ) (j : ℕ) : ℝ :=
  if h : j < n then x ⟨j,h⟩ else 0

theorem sectionExtension_fin {n : ℕ} (x : Fin n → ℝ) (j : Fin n) :
    sectionExtension x j = x j := by simp [sectionExtension, j.isLt]

theorem sectionExtension_zero {n : ℕ} (x : Fin n → ℝ) {j : ℕ} (hj : n ≤ j) :
    sectionExtension x j = 0 := by simp [sectionExtension, Nat.not_lt.mpr hj]

theorem sectionExtension_sum {n k : ℕ} (h : n ≤ k) (x : Fin n → ℝ)
    (f : ℕ → ℝ → ℝ) (hf : ∀ j, f j 0 = 0) :
    (∑ j ∈ Finset.range k, f j (sectionExtension x j)) =
      ∑ j : Fin n, f j (x j) := by
  have H : (∑ j ∈ Finset.range n, f j (sectionExtension x j)) =
      ∑ j : Fin n, f j (x j) := by
    rw [← Fin.sum_univ_eq_sum_range (fun j => f j (sectionExtension x j))]
    simp_rw [sectionExtension_fin]
  rw [← H]
  symm
  apply Finset.sum_subset (Finset.range_subset_range.mpr h)
  intro j _ hj
  rw [sectionExtension_zero x (Nat.le_of_not_gt (fun hh => hj (Finset.mem_range.mpr hh))), hf]

theorem sectionExtension_power_sum {n k : ℕ} (h : n ≤ k) {p : ℝ} (hp : 0 < p)
    (x : Fin n → ℝ) :
    (∑ j : Fin k, |sectionExtension x j| ^ p) = ∑ j : Fin n, |x j| ^ p := by
  rw [Fin.sum_univ_eq_sum_range (fun j => |sectionExtension x j| ^ p)]
  exact sectionExtension_sum h x (fun _ u => |u| ^ p) (fun _ => by simp [Real.zero_rpow hp.ne'])

theorem sectionExtension_row_sum {n k : ℕ} (h : n ≤ k) (M : ℕ → ℕ → ℝ)
    (x : Fin n → ℝ) (i : ℕ) :
    (∑ j : Fin k, M i j * sectionExtension x j) = ∑ j : Fin n, M i j * x j := by
  rw [Fin.sum_univ_eq_sum_range (fun j => M i j * sectionExtension x j)]
  exact sectionExtension_sum h x (fun j u => M i j * u) (fun _ => mul_zero _)

theorem sectionExtension_summable {n : ℕ} (x : Fin n → ℝ)
    (f : ℕ → ℝ → ℝ) (hf : ∀ j, f j 0 = 0) :
    Summable (fun j => f j (sectionExtension x j)) := by
  apply summable_of_ne_finset_zero (s := Finset.range n)
  intro j hj
  rw [sectionExtension_zero x (Nat.le_of_not_gt (fun hh => hj (Finset.mem_range.mpr hh))), hf]

theorem sectionExtension_tsum {n : ℕ} (x : Fin n → ℝ)
    (f : ℕ → ℝ → ℝ) (hf : ∀ j, f j 0 = 0) :
    (∑' j, f j (sectionExtension x j)) = ∑ j : Fin n, f j (x j) := by
  rw [tsum_eq_sum (s := Finset.range n) (fun j hj => by
    rw [sectionExtension_zero x (Nat.le_of_not_gt (fun hh => hj (Finset.mem_range.mpr hh))), hf])]
  exact sectionExtension_sum le_rfl x f hf

theorem sectionOperator_monotone (M : ℕ → ℕ → ℝ) {p q : ℝ}
    (hp : 0 < p) (hq : 0 < q) :
    Monotone (fun n : ℕ => matrixOperator p q (fun (i j : Fin n) => M i j)) := by
  intro n k hnk
  apply (Real.rpow_le_rpow_iff (matrixOperator_nonneg hp hq _) (matrixOperator_nonneg hp hq _) hq).mp
  rw [matrixOperator_pow hp hq, matrixOperator_pow hp hq]
  unfold matrixPowerSup
  letI : Nonempty (MatrixTestBall n p) := ⟨matrixTestZero n p hp⟩
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨x,rfl⟩
  let z : MatrixTestBall k p := ⟨fun j => sectionExtension x.val j, by
    rw [sectionExtension_power_sum hnk hp]; exact x.property⟩
  refine le_trans ?_ (le_csSup (matrixPowerSup_bdd hp hq.le (fun (i j : Fin k) => M i j))
    (Set.mem_range_self z))
  change (∑ i : Fin n, |∑ j : Fin n, M i j * x.val j| ^ q) ≤
    ∑ i : Fin k, |∑ j : Fin k, M i j * sectionExtension x.val j| ^ q
  simp_rw [sectionExtension_row_sum hnk M x.val]
  rw [Fin.sum_univ_eq_sum_range (fun i => |∑ j : Fin n, M i j * x.val j| ^ q),
      Fin.sum_univ_eq_sum_range (fun i => |∑ j : Fin n, M i j * x.val j| ^ q)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr hnk)
    (fun _ _ _ => Real.rpow_nonneg (abs_nonneg _) _)

/-- Infinite boundedness for all summable inputs at positive finite exponents. -/
def infiniteMatrixBound (M : ℕ → ℕ → ℝ) (p q S : ℝ) : Prop :=
  ∀ x : ℕ → ℝ, Summable (fun j => |x j| ^ p) →
    (∀ i, Summable (fun j => |M i j * x j|)) ∧
    Summable (fun i => |∑' j, M i j * x j| ^ q) ∧
    (∑' i, |∑' j, M i j * x j| ^ q) ≤ S ^ q * (∑' j, |x j| ^ p) ^ (q/p)

theorem sectionOperator_bound_iff (M : ℕ → ℕ → ℝ) {p q S : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hS : 0 ≤ S) :
    (∀ n : ℕ, matrixOperator p q (fun (i j : Fin n) => M i j) ≤ S) ↔
      infiniteMatrixBound M p q S := by
  constructor
  · intro h x hx
    have hB : 0 ≤ ∑' j, |x j| ^ p := tsum_nonneg (fun _ => Real.rpow_nonneg (abs_nonneg _) _)
    exact section_concrete_operator_bound M x hp hq hS hB h (fun n =>
      hx.sum_le_tsum (Finset.range n) (fun _ _ => Real.rpow_nonneg (abs_nonneg _) _))
  · intro h n
    apply (Real.rpow_le_rpow_iff (matrixOperator_nonneg hp hq _) hS hq).mp
    rw [matrixOperator_pow hp hq]
    unfold matrixPowerSup
    letI : Nonempty (MatrixTestBall n p) := ⟨matrixTestZero n p hp⟩
    apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨x,rfl⟩
    let z := sectionExtension x.val
    have hzs : Summable (fun j => |z j| ^ p) :=
      sectionExtension_summable x.val (fun _ t => |t| ^ p) (fun _ => by simp [Real.zero_rpow hp.ne'])
    have hzp : (∑' j, |z j| ^ p) ≤ 1 := by
      rw [sectionExtension_tsum x.val (fun _ t => |t| ^ p) (fun _ => by simp [Real.zero_rpow hp.ne'])]
      exact x.property
    obtain ⟨_,hout,hbound⟩ := h z hzs
    have hb : (∑ i ∈ Finset.range n, |∑' j, M i j * z j| ^ q) ≤ S ^ q := by
      refine (hout.sum_le_tsum (Finset.range n) (fun _ _ => Real.rpow_nonneg (abs_nonneg _) _)).trans (hbound.trans ?_)
      calc
        _ ≤ S ^ q * 1 ^ (q/p) := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (tsum_nonneg (fun _ => Real.rpow_nonneg (abs_nonneg _) _)) hzp (div_nonneg hq.le hp.le))
          (Real.rpow_nonneg hS _)
        _ = _ := by simp
    change (∑ i : Fin n, |∑ j : Fin n, M i j * x.val j| ^ q) ≤ S ^ q
    have he : ∀ i : ℕ, (∑' j, M i j * z j) = ∑ j : Fin n, M i j * x.val j := by
      intro i
      exact sectionExtension_tsum x.val (fun j t => M i j * t) (fun _ => mul_zero _)
    simp_rw [he] at hb
    rw [Fin.sum_univ_eq_sum_range (fun i => |∑ j : Fin n, M i j * x.val j| ^ q)]
    exact hb

/-- Extended norm defined directly by all finite section norms. -/
@[expose] noncomputable def infiniteSectionNorm (M : ℕ → ℕ → ℝ) (p q : ℝ) : ℝ≥0∞ :=
  ⨆ n : ℕ, ENNReal.ofReal (matrixOperator p q (fun (i j : Fin n) => M i j))

theorem infiniteSectionNorm_le_iff (M : ℕ → ℕ → ℝ) {p q S : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hS : 0 ≤ S) :
    infiniteSectionNorm M p q ≤ ENNReal.ofReal S ↔ infiniteMatrixBound M p q S := by
  rw [← sectionOperator_bound_iff M hp hq hS]
  simp only [infiniteSectionNorm, iSup_le_iff, ENNReal.ofReal_le_ofReal_iff hS]

theorem infiniteSectionNorm_finite_iff (M : ℕ → ℕ → ℝ) {p q : ℝ}
    (hp : 0 < p) (hq : 0 < q) :
    infiniteSectionNorm M p q < ⊤ ↔ ∃ S : ℝ, 0 ≤ S ∧ infiniteMatrixBound M p q S := by
  constructor
  · intro h
    refine ⟨(infiniteSectionNorm M p q).toReal, ENNReal.toReal_nonneg,
      (infiniteSectionNorm_le_iff M hp hq ENNReal.toReal_nonneg).mp ?_⟩
    rw [ENNReal.ofReal_toReal h.ne]
  · rintro ⟨S,hS,hB⟩
    exact lt_of_le_of_lt ((infiniteSectionNorm_le_iff M hp hq hS).mpr hB) ENNReal.ofReal_lt_top

theorem infiniteSectionNorm_eq_inf_bound (M : ℕ → ℕ → ℝ) {p q : ℝ}
    (hp : 0 < p) (hq : 0 < q) :
    infiniteSectionNorm M p q =
      sInf {t : ℝ≥0∞ | t = ⊤ ∨ ∃ S : ℝ, 0 ≤ S ∧ infiniteMatrixBound M p q S ∧ t = ENNReal.ofReal S} := by
  apply le_antisymm
  · apply le_sInf
    intro t ht
    rcases ht with rfl | ⟨S,hS,hB,rfl⟩
    · exact le_top
    · exact (infiniteSectionNorm_le_iff M hp hq hS).mpr hB
  · apply sInf_le
    by_cases h : infiniteSectionNorm M p q = ⊤
    · exact Or.inl h
    · right
      refine ⟨(infiniteSectionNorm M p q).toReal, ENNReal.toReal_nonneg, ?_, (ENNReal.ofReal_toReal h).symm⟩
      apply (infiniteSectionNorm_le_iff M hp hq ENNReal.toReal_nonneg).mp
      rw [ENNReal.ofReal_toReal h]

theorem infiniteSectionNorm_limit (M : ℕ → ℕ → ℝ) {p q : ℝ}
    (hp : 0 < p) (hq : 0 < q) :
    Tendsto (fun n : ℕ => ENNReal.ofReal (matrixOperator p q (fun (i j : Fin n) => M i j)))
      atTop (𝓝 (infiniteSectionNorm M p q)) :=
  tendsto_atTop_iSup (fun _ _ h => ENNReal.ofReal_le_ofReal (sectionOperator_monotone M hp hq h))

theorem infiniteSectionNorm_measurable {Ω : Type*} [MeasurableSpace Ω]
    (M : ℕ → ℕ → Ω → ℝ) {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hm : ∀ i j, Measurable (M i j)) :
    Measurable (fun ω => infiniteSectionNorm (fun i j => M i j ω) p q) :=
  Measurable.iSup (fun n => (matrixOperator_measurable hp hq (fun (i j : Fin n) => M i j) (fun i j => hm i j)).ennreal_ofReal)

theorem infiniteSectionNorm_pow_eq (M : ℕ → ℕ → ℝ) {p q r : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) :
    infiniteSectionNorm M p q ^ r =
      ⨆ n : ℕ, ENNReal.ofReal ((matrixOperator p q (fun (i j : Fin n) => M i j)) ^ r) := by
  let f := fun n : ℕ => ENNReal.ofReal (matrixOperator p q (fun (i j : Fin n) => M i j))
  have hf : Monotone f := fun _ _ h => ENNReal.ofReal_le_ofReal (sectionOperator_monotone M hp hq h)
  have hfp : Monotone (fun n => f n ^ r) := fun _ _ h => ENNReal.rpow_le_rpow (hf h) hr.le
  have HL := (ENNReal.continuous_rpow_const (y := r)).continuousAt.tendsto.comp (infiniteSectionNorm_limit M hp hq)
  have HR := tendsto_atTop_iSup hfp
  have E := tendsto_nhds_unique HL HR
  simpa only [f, ENNReal.ofReal_rpow_of_nonneg (matrixOperator_nonneg hp hq _) hr.le] using E

/-- Uniform moments of the actual finite sections imply the infinite moment
    estimate and almost sure boundedness. -/
theorem infiniteSectionNorm_moment {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (M : ℕ → ℕ → Ω → ℝ) {p q r : ℝ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (hm : ∀ i j, Measurable (M i j)) {C : ℝ≥0∞}
    (hC : ∀ n : ℕ, (∫⁻ ω, ENNReal.ofReal ((matrixOperator p q (fun (i j : Fin n) => M i j ω)) ^ r) ∂μ) ≤ C) :
    (∫⁻ ω, infiniteSectionNorm (fun i j => M i j ω) p q ^ r ∂μ) ≤ C ∧
    (C < ⊤ → ∀ᵐ ω ∂μ, ∃ S : ℝ, 0 ≤ S ∧ infiniteMatrixBound (fun i j => M i j ω) p q S) := by
  let F := fun (n : ℕ) ω => ENNReal.ofReal ((matrixOperator p q (fun (i j : Fin n) => M i j ω)) ^ r)
  have hmeas : ∀ n, Measurable (F n) := by
    intro n
    exact ((Real.continuous_rpow_const hr.le).measurable.comp
      (matrixOperator_measurable hp hq (fun (i j : Fin n) => M i j) (fun i j => hm i j))).ennreal_ofReal
  have hmono : Monotone F := by
    intro n k hnk ω
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (matrixOperator_nonneg hp hq _)
      (sectionOperator_monotone (fun i j => M i j ω) hp hq hnk) hr.le)
  have he : ∀ ω, infiniteSectionNorm (fun i j => M i j ω) p q ^ r = ⨆ n, F n ω :=
    fun ω => infiniteSectionNorm_pow_eq (fun i j => M i j ω) hp hq hr
  refine ⟨?_,?_⟩
  · simp_rw [he]
    exact (section_moment_lintegral μ F hmeas hmono hC).2
  · intro hfin
    filter_upwards [section_moment_finite_ae μ F hmeas hmono hC hfin] with ω hw
    rw [← he] at hw
    exact (infiniteSectionNorm_finite_iff (fun i j => M i j ω) hp hq).mp
      ((ENNReal.rpow_lt_top_iff_of_pos hr).mp hw)

#print axioms infiniteSectionNorm_moment
#print axioms infiniteSectionNorm_le_iff
#print axioms infiniteSectionNorm_finite_iff
#print axioms infiniteSectionNorm_eq_inf_bound
#print axioms infiniteSectionNorm_limit
#print axioms infiniteSectionNorm_measurable
#print axioms infiniteSectionNorm_pow_eq
#print axioms sectionExtension_fin
#print axioms sectionExtension_zero
#print axioms sectionExtension_sum
#print axioms sectionExtension_power_sum
#print axioms sectionExtension_row_sum
#print axioms sectionExtension_summable
#print axioms sectionExtension_tsum
#print axioms sectionOperator_monotone
#print axioms sectionOperator_bound_iff
end APSS
