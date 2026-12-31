import APSS_SectionEquality
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Normed.Operator.Basic

open scoped ENNReal
namespace APSS
noncomputable section
set_option maxHeartbeats 1500000

/-- Turn an infinite matrix bound into a bounded linear map of actual sequence spaces. -/
theorem infiniteMatrixBound_exists_clm (M : ℕ → ℕ → ℝ) {p q S : ℝ}
    (hp : 1 ≤ p) (hq : 1 ≤ q) (hS : 0 ≤ S)
    [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal q)]
    (H : infiniteMatrixBound M p q S) :
    ∃ T : lp (fun _ : ℕ => ℝ) (ENNReal.ofReal p) →L[ℝ]
      lp (fun _ : ℕ => ℝ) (ENNReal.ofReal q),
      ‖T‖ ≤ S ∧ ∀ x i, T x i = ∑' j, M i j * x j := by
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  have hpr : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp0.le
  have hqr : (ENNReal.ofReal q).toReal = q := ENNReal.toReal_ofReal hq0.le
  have hx (x : lp (fun _ : ℕ => ℝ) (ENNReal.ofReal p)) : Summable (fun j => |x j| ^ p) := by
    simpa only [Real.norm_eq_abs, hpr] using (lp.memℓp x).summable (by simpa only [hpr] using hp0)
  let T : lp (fun _ : ℕ => ℝ) (ENNReal.ofReal p) →ₗ[ℝ] lp (fun _ : ℕ => ℝ) (ENNReal.ofReal q) :=
    { toFun := fun x => ⟨fun i => ∑' j, M i j * x j, memℓp_gen (by simpa only [Real.norm_eq_abs, hqr] using (H x (hx x)).2.1)⟩
      map_add' := by
        intro x y
        apply lp.ext
        funext i
        change (∑' j, M i j * (x + y) j) = (∑' j, M i j * x j) + (∑' j, M i j * y j)
        simp_rw [lp.coeFn_add, Pi.add_apply, mul_add]
        exact ((H x (hx x)).1 i).of_norm.tsum_add (((H y (hx y)).1 i).of_norm)
      map_smul' := by
        intro c x
        apply lp.ext
        funext i
        change (∑' j, M i j * (c • x) j) = c * (∑' j, M i j * x j)
        simp_rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mul_left_comm (M i _) c]
        exact tsum_mul_left }
  have hnorm (x) : ‖T x‖ ≤ S * ‖x‖ := by
    apply lp.norm_le_of_tsum_le (by simpa only [hqr] using hq0) (mul_nonneg hS (norm_nonneg _))
    change (∑' i, ‖(∑' j, M i j * x j)‖ ^ (ENNReal.ofReal q).toReal) ≤ (S * ‖x‖) ^ (ENNReal.ofReal q).toReal
    simp only [Real.norm_eq_abs, hqr]
    refine (H x (hx x)).2.2.trans ?_
    have E := lp.norm_rpow_eq_tsum (by simpa only [hpr] using hp0) x
    simp only [hpr, Real.norm_eq_abs] at E
    rw [← E, ← Real.rpow_mul (norm_nonneg x), show p*(q/p) = q by field_simp, Real.mul_rpow hS (norm_nonneg _)]
  exact ⟨T.mkContinuous S hnorm, T.mkContinuous_norm_le hS hnorm, fun x i => rfl⟩

theorem infiniteMatrixBound_of_clm (M : ℕ → ℕ → ℝ) {p q S : ℝ}
    (hp : 1 ≤ p) (hq : 1 ≤ q)
    [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal q)]
    (H : infiniteMatrixBound M p q S)
    (T : lp (fun _ : ℕ => ℝ) (ENNReal.ofReal p) →L[ℝ] lp (fun _ : ℕ => ℝ) (ENNReal.ofReal q))
    (HT : ∀ x i, T x i = ∑' j, M i j * x j) :
    infiniteMatrixBound M p q ‖T‖ := by
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  have hpr : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp0.le
  have hqr : (ENNReal.ofReal q).toReal = q := ENNReal.toReal_ofReal hq0.le
  intro x hx
  obtain ⟨hrows,hout,_⟩ := H x hx
  refine ⟨hrows,hout,?_⟩
  let u : lp (fun _ : ℕ => ℝ) (ENNReal.ofReal p) := ⟨x, memℓp_gen (by simpa only [Real.norm_eq_abs,hpr] using hx)⟩
  have Eu := lp.norm_rpow_eq_tsum (by simpa only [hpr] using hp0) u
  have ET := lp.norm_rpow_eq_tsum (by simpa only [hqr] using hq0) (T u)
  simp only [hpr, Real.norm_eq_abs] at Eu
  simp only [hqr, Real.norm_eq_abs, HT] at ET
  change ‖u‖ ^ p = ∑' j, |x j| ^ p at Eu
  change ‖T u‖ ^ q = ∑' i, |∑' j, M i j * x j| ^ q at ET
  rw [← Eu, ← ET, ← Real.rpow_mul (norm_nonneg u), show p*(q/p)=q by field_simp, ← Real.mul_rpow (norm_nonneg T) (norm_nonneg u)]
  exact Real.rpow_le_rpow (norm_nonneg _) (T.le_opNorm u) hq0.le


/-- A finite extended section norm is precisely the operator norm of the
bounded linear map associated with the matrix. -/
theorem infiniteSectionNorm_exists_clm (M : ℕ → ℕ → ℝ) {p q : ℝ}
    (hp : 1 ≤ p) (hq : 1 ≤ q)
    [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal q)]
    (hfin : infiniteSectionNorm M p q < ⊤) :
    ∃ T : lp (fun _ : ℕ => ℝ) (ENNReal.ofReal p) →L[ℝ] lp (fun _ : ℕ => ℝ) (ENNReal.ofReal q),
      infiniteSectionNorm M p q = ENNReal.ofReal ‖T‖ ∧ ∀ x i, T x i = ∑' j, M i j * x j := by
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  let S := (infiniteSectionNorm M p q).toReal
  have hS : 0 ≤ S := ENNReal.toReal_nonneg
  have hSrepr : ENNReal.ofReal S = infiniteSectionNorm M p q := ENNReal.ofReal_toReal hfin.ne
  have H := (infiniteSectionNorm_le_iff M hp0 hq0 hS).mp (hSrepr.symm.le)
  obtain ⟨T,hT,hformula⟩ := infiniteMatrixBound_exists_clm M hp hq hS H
  refine ⟨T,le_antisymm ?_ ?_,hformula⟩
  · exact (infiniteSectionNorm_le_iff M hp0 hq0 (norm_nonneg T)).mpr
      (infiniteMatrixBound_of_clm M hp hq H T hformula)
  · exact (ENNReal.ofReal_le_ofReal hT).trans hSrepr.le

#print axioms infiniteMatrixBound_exists_clm
#print axioms infiniteMatrixBound_of_clm
#print axioms infiniteSectionNorm_exists_clm

end
end APSS
