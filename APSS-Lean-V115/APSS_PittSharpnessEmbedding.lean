import APSS_PittOperator
import APSS_MatrixHomogeneity
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

open MeasureTheory
open scoped ENNReal BigOperators
namespace APSS
noncomputable section

/-- Zero extension of a finite matrix to the natural-number coordinates. -/
def pittFinitePad {n : ℕ} (A : Fin n → Fin n → ℝ) (i j : ℕ) : ℝ :=
  sectionExtension (fun k => sectionExtension (A k) j) i

theorem pittFinitePad_fin {n : ℕ} (A : Fin n → Fin n → ℝ) (i j : Fin n) :
    pittFinitePad A i j = A i j := by
  simp only [pittFinitePad,sectionExtension_fin]

theorem pittFinitePad_row_zero {n : ℕ} (A : Fin n → Fin n → ℝ) {i : ℕ}
    (hi : n ≤ i) (j : ℕ) : pittFinitePad A i j = 0 := by
  exact sectionExtension_zero _ hi

theorem pittFinitePad_row {n : ℕ} (A : Fin n → Fin n → ℝ) (i : Fin n) (j : ℕ) :
    pittFinitePad A i j = sectionExtension (A i) j := by
  simp [pittFinitePad,sectionExtension_fin]

theorem pittFinitePad_bound {n : ℕ} {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (A : Fin n → Fin n → ℝ) :
    infiniteMatrixBound (pittFinitePad A) p q (matrixOperator p q A) := by
  intro x hx
  let y : Fin n → ℝ := fun j => x j
  let z : Fin n → ℝ := fun i => ∑ j, A i j * y j
  have Hrow (i : ℕ) : Summable (fun j => |pittFinitePad A i j * x j|) := by
    by_cases hi : i<n
    · let k : Fin n := ⟨i,hi⟩
      change Summable (fun j => |pittFinitePad A k j * x j|)
      simp_rw [pittFinitePad_row]
      exact sectionExtension_summable (A k) (fun j t => |t*x j|) (fun _ => by simp)
    · simp [pittFinitePad_row_zero A (Nat.le_of_not_gt hi)]
  have Hout (i : ℕ) : (∑' j, pittFinitePad A i j*x j) = sectionExtension z i := by
    by_cases hi : i<n
    · let k : Fin n := ⟨i,hi⟩
      change (∑' j, pittFinitePad A k j*x j) = sectionExtension z k
      rw [sectionExtension_fin]
      simp_rw [pittFinitePad_row]
      exact sectionExtension_tsum (A k) (fun j t => t*x j) (fun _ => zero_mul _)
    · simp [pittFinitePad_row_zero A (Nat.le_of_not_gt hi), sectionExtension_zero z (Nat.le_of_not_gt hi)]
  refine ⟨Hrow, ?_, ?_⟩
  · simp_rw [Hout]
    exact sectionExtension_summable z (fun _ t => |t|^q) (fun _ => by simp [Real.zero_rpow hq.ne'])
  · simp_rw [Hout]
    rw [sectionExtension_tsum z (fun _ t => |t|^q) (fun _ => by simp [Real.zero_rpow hq.ne'])]
    have Hy : (∑ j, |y j|^p) ≤ ∑' j, |x j|^p := by
      dsimp [y]
      rw [Fin.sum_univ_eq_sum_range (fun j => |x j|^p)]
      exact hx.sum_le_tsum _ (fun _ _ => Real.rpow_nonneg (abs_nonneg _) _)
    exact (matrixOperator_global hp hq A y).trans
      (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) Hy (by positivity))
        (Real.rpow_nonneg (matrixOperator_nonneg hp hq A) _))

theorem pittFinitePad_sectionNorm {n : ℕ} {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (A : Fin n → Fin n → ℝ) :
    infiniteSectionNorm (pittFinitePad A) p q = ENNReal.ofReal (matrixOperator p q A) := by
  apply le_antisymm
  · exact (infiniteSectionNorm_le_iff _ hp hq (matrixOperator_nonneg hp hq A)).mpr (pittFinitePad_bound hp hq A)
  · unfold infiniteSectionNorm
    have H := le_iSup (fun k : ℕ => ENNReal.ofReal
      (matrixOperator p q (fun (i j : Fin k) => pittFinitePad A i j))) n
    simpa only [pittFinitePad_fin] using H

theorem pittFinitePad_exists_clm {n : ℕ} {p q : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal q)]
    (A : Fin n → Fin n → ℝ) :
    ∃ T : lp (fun _ : ℕ => ℝ) (ENNReal.ofReal p) →L[ℝ] lp (fun _ : ℕ => ℝ) (ENNReal.ofReal q),
      ‖T‖ ≤ matrixOperator p q A ∧
      (∀ i j : ℕ, T (lp.single (ENNReal.ofReal p) j 1) i = pittFinitePad A i j) ∧
      (∀ x i, n ≤ i → T x i = 0) := by
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  obtain ⟨T,hT,HT⟩ := infiniteMatrixBound_exists_clm _ hp hq
    (matrixOperator_nonneg hp0 hq0 A) (pittFinitePad_bound hp0 hq0 A)
  refine ⟨T,hT,?_,?_⟩
  · intro i j
    rw [HT]
    rw [tsum_eq_single j]
    · simp [lp.single_apply]
    · intro k hk
      simp [lp.single_apply,Pi.single_eq_of_ne hk]
  · intro x i hi
    rw [HT]
    simp [pittFinitePad_row_zero A hi]

#print axioms pittFinitePad_bound
#print axioms pittFinitePad_sectionNorm
#print axioms pittFinitePad_exists_clm
end
end APSS
