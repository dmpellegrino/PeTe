import APSS_SectionInfinityActual
open Set Filter MeasureTheory
open scoped BigOperators ENNReal Topology
namespace APSS
noncomputable section
set_option maxHeartbeats 1000000

theorem infinity_input_rescale_row (M : ℕ → ℕ → ℝ) (x : ℕ → ℝ) {B : ℝ} (hB : 0<B)
    (hs : ∀ i, Summable (fun j=>|M i j*(x j/B)|)) :
    (∀ i,Summable (fun j=>|M i j*x j|)) ∧
      ∀ i, (∑' j,M i j*x j) = B*(∑' j,M i j*(x j/B)) := by
  have he (i j : ℕ) : M i j*x j = B*(M i j*(x j/B)) := by field_simp
  refine ⟨?_,?_⟩
  · intro i
    simp_rw [he i,abs_mul,abs_of_pos hB]
    simpa only [abs_mul] using (hs i).mul_left B
  · intro i
    simp_rw [he i,tsum_mul_left]

theorem infiniteMatrixBoundToInfinity_global (M : ℕ → ℕ → ℝ) {p S B : ℝ}
    (_hp : 0<p) (hB : 0<B) (hM : infiniteMatrixBoundToInfinity M p S)
    (x : ℕ → ℝ) (hx : Summable (fun j=>|x j|^p)) (hxB : (∑' j,|x j|^p) ≤ B^p) :
    (∀ i,Summable (fun j=>|M i j*x j|)) ∧
      ∀ i, |∑' j,M i j*x j| ≤ B*S := by
  have he (j : ℕ) : |x j/B|^p = |x j|^p / B^p := by
    rw [abs_div,abs_of_pos hB,Real.div_rpow (abs_nonneg _) hB.le]
  have hnorm : Summable (fun j=>|x j/B|^p) := by
    simp_rw [he,div_eq_mul_inv]
    exact hx.mul_right _
  have hsum : (∑' j,|x j/B|^p) ≤ 1 := by
    simp_rw [he,div_eq_mul_inv,tsum_mul_right]
    rw [← div_eq_mul_inv]
    exact (div_le_one (Real.rpow_pos_of_pos hB _)).mpr hxB
  obtain ⟨hs,H⟩ := hM (fun j=>x j/B) hnorm hsum
  obtain ⟨habs,hE⟩ := infinity_input_rescale_row M x hB hs
  refine ⟨habs,fun i=>?_⟩
  rw [hE,abs_mul,abs_of_pos hB]
  exact mul_le_mul_of_nonneg_left (H i) hB.le

theorem infiniteMatrixBoundFromInfinity_global (M : ℕ → ℕ → ℝ) {q S B : ℝ}
    (hB : 0<B) (hM : infiniteMatrixBoundFromInfinity M q S)
    (x : ℕ → ℝ) (hx : ∀ j,|x j|≤B) :
    (∀ i,Summable (fun j=>|M i j*x j|)) ∧ Summable (fun i=>|∑' j,M i j*x j|^q) ∧
      (∑' i,|∑' j,M i j*x j|^q) ≤ B^q*S^q := by
  have hnorm (j : ℕ) : |x j/B|≤1 := by
    rw [abs_div,abs_of_pos hB]
    exact (div_le_one hB).mpr (hx j)
  obtain ⟨hs,hout,H⟩ := hM (fun j=>x j/B) hnorm
  obtain ⟨habs,hE⟩ := infinity_input_rescale_row M x hB hs
  refine ⟨habs,?_,?_⟩
  · simp_rw [hE,abs_mul,abs_of_pos hB,Real.mul_rpow hB.le (abs_nonneg _)]
    exact hout.mul_left _
  · simp_rw [hE,abs_mul,abs_of_pos hB,Real.mul_rpow hB.le (abs_nonneg _),tsum_mul_left]
    exact mul_le_mul_of_nonneg_left H (Real.rpow_nonneg hB.le _)

theorem infiniteMatrixBoundInfinityInfinity_global (M : ℕ → ℕ → ℝ) {S B : ℝ}
    (hB : 0<B) (hM : infiniteMatrixBoundInfinityInfinity M S)
    (x : ℕ → ℝ) (hx : ∀ j,|x j|≤B) :
    (∀ i,Summable (fun j=>|M i j*x j|)) ∧
      ∀ i, |∑' j,M i j*x j| ≤ B*S := by
  have hnorm (j : ℕ) : |x j/B|≤1 := by
    rw [abs_div,abs_of_pos hB]
    exact (div_le_one hB).mpr (hx j)
  obtain ⟨hs,H⟩ := hM (fun j=>x j/B) hnorm
  obtain ⟨habs,hE⟩ := infinity_input_rescale_row M x hB hs
  refine ⟨habs,fun i=>?_⟩
  rw [hE,abs_mul,abs_of_pos hB]
  exact mul_le_mul_of_nonneg_left (H i) hB.le

#print axioms infinity_input_rescale_row
#print axioms infiniteMatrixBoundToInfinity_global
#print axioms infiniteMatrixBoundFromInfinity_global
#print axioms infiniteMatrixBoundInfinityInfinity_global
end
end APSS
