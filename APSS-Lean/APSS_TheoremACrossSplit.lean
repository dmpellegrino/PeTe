import APSS_TheoremACrossHeavyRowsComplete
import APSS_TheoremACrossTriangle
import APSS_TheoremACrossExponents
open Set MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
namespace APSS
noncomputable section
set_option maxHeartbeats 1600000

def crossClipped (x : ℝ) : ℝ := if |x| ≤ 1 then x else 0
def crossHeavy (x : ℝ) : ℝ := if |x| ≤ 1 then 0 else x

theorem cross_split_scalar (x : ℝ) :
    crossClipped x + crossHeavy x = x ∧
      (crossClipped x)^2 ≤ min (x^2) 1 ∧ |crossHeavy x| ≤ |x| ∧
      (crossHeavy x ≠ 0 → 1 ≤ x^2) := by
  by_cases h : |x| ≤ 1
  · have h₂ : x^2 ≤ 1 := by nlinarith [sq_abs x,abs_nonneg x]
    simp [crossClipped,crossHeavy,h,h₂,abs_nonneg]
  · have h₂ : 1 ≤ x^2 := by
      have H := (lt_of_not_ge h)
      nlinarith [sq_abs x,abs_nonneg x]
    simp [crossClipped,crossHeavy,h,h₂]

theorem cross_clipped_measurable : Measurable crossClipped := by
  unfold crossClipped
  exact measurable_id.ite (measurableSet_le continuous_abs.measurable measurable_const) measurable_const

theorem cross_heavy_measurable : Measurable crossHeavy := by
  unfold crossHeavy
  exact measurable_const.ite (measurableSet_le continuous_abs.measurable measurable_const) measurable_id

/-- A row normalized by the optimal weights has total variance at most one. -/
theorem cross_normalized_row_variance {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (A ν : ι → ℝ)
    {a r : ℝ} (ha : 0 < a) (hr : 2 ≤ r) (hν : ∀ j, 0 < ν j)
    (hA : ∃ j, A j ≠ 0)
    (Z : ι → Ω → ℝ) (hm : ∀ j, Measurable (Z j))
    (hi : ∀ j, Integrable (fun ω => |Z j ω|^r) μ)
    (hZ : ∀ j, (∫ ω, |Z j ω|^r ∂μ) ≤ 1) :
    let L := Real.sqrt (∑ j, (A j)^2*(ν j)^(-2*a))
    let z := fun j ω => (A j/(L*(ν j)^a))*Z j ω
    0 < L ∧ (∀ j, Integrable (fun ω => (z j ω)^2) μ) ∧
      (∑ j, ∫ ω, (z j ω)^2 ∂μ) ≤ 1 := by
  dsimp
  let S := ∑ j, (A j)^2*(ν j)^(-2*a)
  let L := Real.sqrt S
  have hS : 0 < S := by
    obtain ⟨j,hj⟩ := hA
    exact (mul_pos (sq_pos_of_ne_zero hj) (Real.rpow_pos_of_pos (hν j) _)).trans_le
      (Finset.single_le_sum (fun j _ => mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (hν j).le _)) (Finset.mem_univ j))
  have hL : 0 < L := Real.sqrt_pos.mpr hS
  let c := fun j => A j/(L*(ν j)^a)
  have hc (j : ι) : (c j)^2=(A j)^2*(ν j)^(-2*a)/S := by
    dsimp [c,L]
    rw [div_pow,mul_pow,Real.sq_sqrt hS.le,← Real.rpow_two ((ν j)^a),← Real.rpow_mul (hν j).le,
      show a*2=2*a by ring,show -2*a=-(2*a) by ring,Real.rpow_neg (hν j).le]
    field_simp [hS.ne',(Real.rpow_pos_of_pos (hν j) (2*a)).ne']
  have hcn : ∑ j, (c j)^2 = 1 := by
    simp_rw [hc,← Finset.sum_div]
    exact div_self hS.ne'
  have hI (j : ι) : Integrable (fun ω => (Z j ω)^2) μ := by
    have hLp := memLp_two_from_abs_moment μ (Z j) hr (hm j) (hi j)
    simpa only [Real.norm_eq_abs,sq_abs,Real.rpow_two,ENNReal.toReal_ofNat] using
      hLp.integrable_norm_rpow (by norm_num) (by norm_num)
  refine ⟨hL,fun j => by
    change Integrable (fun ω => (c j*Z j ω)^2) μ
    simp_rw [mul_pow]
    exact (hI j).const_mul _,?_⟩
  change (∑ j, ∫ ω, (c j*Z j ω)^2 ∂μ) ≤ 1
  simp_rw [mul_pow,integral_const_mul]
  calc
    _ ≤ ∑ j, (c j)^2*1 := Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
      (by have H := theoremA_variance_from_moment μ (Z j) hr (K := 1) zero_le_one (hm j) (hi j) (by simpa using hZ j); simpa using H) (sq_nonneg _)
    _ = 1 := by simpa using hcn

#print axioms cross_split_scalar
#print axioms cross_clipped_measurable
#print axioms cross_heavy_measurable
#print axioms cross_normalized_row_variance
end
end APSS
