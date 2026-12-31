import APSS_SectionEquality
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Normed.Operator.Basic

open scoped ENNReal
namespace APSS
noncomputable section
set_option maxHeartbeats 1500000

theorem clm_matrix_bound {p q : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal q)]
    (T : lp (fun _ : ℕ => ℝ) (ENNReal.ofReal p) →L[ℝ] lp (fun _ : ℕ => ℝ) (ENNReal.ofReal q)) :
    infiniteMatrixBound (fun i j => T (lp.single (ENNReal.ofReal p) j (1 : ℝ)) i) p q ‖T‖ := by
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  have hpr : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp0.le
  have hqr : (ENNReal.ofReal q).toReal = q := ENNReal.toReal_ofReal hq0.le
  apply (sectionOperator_bound_iff _ hp0 hq0 (norm_nonneg T)).mp
  intro n
  apply (Real.rpow_le_rpow_iff (matrixOperator_nonneg hp0 hq0 _) (norm_nonneg T) hq0).mp
  rw [matrixOperator_pow hp0 hq0]
  letI : Nonempty (MatrixTestBall n p) := ⟨matrixTestZero n p hp0⟩
  unfold matrixPowerSup
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨x,rfl⟩
  let u : lp (fun _ : ℕ => ℝ) (ENNReal.ofReal p) := ∑ j ∈ Finset.range n, lp.single (ENNReal.ofReal p) j (sectionExtension x.val j)
  have hU : ‖u‖ ^ p = ∑ j : Fin n, |x.val j| ^ p := by
    have E := lp.norm_sum_single (by simpa only [hpr] using hp0) (E := fun _ : ℕ => ℝ) (p := ENNReal.ofReal p) (sectionExtension x.val) (Finset.range n)
    simp only [Real.norm_eq_abs, hpr] at E
    change ‖u‖ ^ p = _ at E
    rw [E]
    exact sectionExtension_sum le_rfl x.val (fun _ t => |t| ^ p) (fun _ => by simp [Real.zero_rpow hp0.ne'])
  have hUle : ‖u‖ ≤ 1 := (Real.rpow_le_rpow_iff (norm_nonneg _) (by norm_num) hp0).mp (by rw [hU, Real.one_rpow]; exact x.property)
  have hs (j : ℕ) (t : ℝ) : lp.single (E := fun _ : ℕ => ℝ) (ENNReal.ofReal p) j t =
      t • lp.single (ENNReal.ofReal p) j (1 : ℝ) := by
    apply lp.ext
    funext k
    rw [lp.coeFn_smul, Pi.smul_apply, lp.single_apply, lp.single_apply]
    by_cases h : k = j <;> simp [h, Pi.single_eq_of_ne]
  have hcoord (i : ℕ) : T u i = ∑ j : Fin n, T (lp.single (ENNReal.ofReal p) j (1 : ℝ)) i * x.val j := by
    change T (∑ j ∈ Finset.range n, lp.single (ENNReal.ofReal p) j (sectionExtension x.val j)) i = _
    rw [map_sum, lp.coeFn_sum, Finset.sum_apply]
    trans ∑ j ∈ Finset.range n, T (lp.single (ENNReal.ofReal p) j (1 : ℝ)) i * sectionExtension x.val j
    · apply Finset.sum_congr rfl
      intro j hj
      rw [hs, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
    · exact sectionExtension_sum le_rfl x.val (fun j t => T (lp.single (ENNReal.ofReal p) j (1:ℝ)) i * t) (fun _ => mul_zero _)
  change (∑ i : Fin n, |∑ j : Fin n, T (lp.single (ENNReal.ofReal p) j (1:ℝ)) i * x.val j| ^ q) ≤ ‖T‖ ^ q
  simp_rw [← hcoord]
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => |T u i| ^ q)]
  have hQ := (lp.memℓp (T u)).summable (by simpa only [hqr] using hq0)
  simp only [hqr, Real.norm_eq_abs] at hQ
  refine (hQ.sum_le_tsum (Finset.range n) (fun _ _ => Real.rpow_nonneg (abs_nonneg _) _)).trans ?_
  have EQ := lp.norm_rpow_eq_tsum (by simpa only [hqr] using hq0) (T u)
  simp only [hqr, Real.norm_eq_abs] at EQ
  rw [← EQ]
  exact Real.rpow_le_rpow (norm_nonneg _) ( (T.le_opNorm u).trans (by simpa using mul_le_mul_of_nonneg_left hUle (norm_nonneg T))) hq0.le

#print axioms clm_matrix_bound
end
end APSS
