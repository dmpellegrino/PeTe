import APSS_TheoremACrossRegime
import Mathlib.Probability.Independence.Integration
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

open Set MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
namespace APSS
noncomputable section
set_option maxHeartbeats 1600000

theorem cross_exp_chord {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.exp x ≤ 1+(Real.exp 1-1)*x := by
  have H := convexOn_exp.2 (Set.mem_univ (0:ℝ)) (Set.mem_univ (1:ℝ))
    (show 0 ≤ 1-x by linarith) hx (show (1-x)+x=1 by ring)
  simp only [smul_eq_mul,mul_zero,mul_one,zero_add,Real.exp_zero] at H
  linarith

/-- Dimension-free exponential bound for independent clipped row variables.
The sum of the entrywise expectations need not exceed one exactly. -/
theorem cross_row_exp {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (T : ι → Ω → ℝ)
    (hm : ∀ j, Measurable (T j)) (hind : iIndepFun T μ)
    (hT : ∀ j ω, 0 ≤ T j ω) (hT1 : ∀ j ω, T j ω ≤ 1)
    (M : ℝ) (hM : (∑ j, ∫ ω, T j ω ∂μ) ≤ M) :
    (∫ ω, Real.exp (∑ j, T j ω) ∂μ) ≤ Real.exp ((Real.exp 1-1)*M) := by
  have he : 0 ≤ Real.exp 1-1 := by linarith [Real.add_one_le_exp (1:ℝ)]
  have hI (j : ι) : Integrable (T j) μ :=
    (integrable_const (1:ℝ)).mono' (hm j).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => by rw [Real.norm_of_nonneg (hT j ω)]; exact hT1 j ω)
  have hE (j : ι) : Integrable (fun ω => Real.exp (T j ω)) μ :=
    (integrable_const (Real.exp 1)).mono' (Real.measurable_exp.comp (hm j)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact Real.exp_le_exp.mpr (hT1 j ω))
  have hJ (j : ι) :
      (∫ ω, Real.exp (T j ω) ∂μ) ≤ Real.exp ((Real.exp 1-1)*(∫ ω, T j ω ∂μ)) := by
    have H := integral_mono_ae (hE j) ((integrable_const (1:ℝ)).add ((hI j).const_mul _))
      (Filter.Eventually.of_forall fun ω => cross_exp_chord (hT j ω) (hT1 j ω))
    change (∫ ω, Real.exp (T j ω) ∂μ) ≤ ∫ ω, 1+(Real.exp 1-1)*T j ω ∂μ at H
    rw [integral_add (integrable_const (1:ℝ)) ((hI j).const_mul _),integral_const_mul,integral_const] at H
    simp only [Measure.real,measure_univ,ENNReal.toReal_one,smul_eq_mul,mul_one] at H
    exact H.trans (by linarith [Real.add_one_le_exp ((Real.exp 1-1)*(∫ ω, T j ω ∂μ))])
  have hindE := hind.comp (fun _ x => Real.exp x) (fun _ => Real.measurable_exp)
  have hprod := hindE.integral_fun_prod_eq_prod_integral (fun j => (Real.measurable_exp.comp (hm j)).aestronglyMeasurable)
  simp only [Function.comp_def] at hprod
  simp_rw [Real.exp_sum]
  rw [hprod]
  calc
    _ ≤ ∏ j, Real.exp ((Real.exp 1-1)*(∫ ω, T j ω ∂μ)) :=
      Finset.prod_le_prod (fun j _ => integral_nonneg fun _ => Real.exp_nonneg _) (fun j _ => hJ j)
    _ = Real.exp ((Real.exp 1-1)*(∑ j, ∫ ω, T j ω ∂μ)) := by rw [Finset.mul_sum,Real.exp_sum]
    _ ≤ _ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hM he)

/-- The row count/truncated mass has dimension-free moments of every positive
order; using a larger integer moment dispenses with finding the sharp constant. -/
theorem cross_row_moment {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (T : ι → Ω → ℝ)
    (hm : ∀ j, Measurable (T j)) (hind : iIndepFun T μ)
    (hT : ∀ j ω, 0 ≤ T j ω) (hT1 : ∀ j ω, T j ω ≤ 1)
    (M u : ℝ) (hM : (∑ j, ∫ ω, T j ω ∂μ) ≤ M)
    (hu : 0 < u) (k : ℕ) (hk : u ≤ k) :
    Integrable (fun ω => (1+∑ j, T j ω)^u) μ ∧
      (∫ ω, (1+∑ j, T j ω)^u ∂μ) ≤
        (k.factorial:ℝ)*Real.exp (1+(Real.exp 1-1)*M) := by
  let H : Ω → ℝ := fun ω => ∑ j, T j ω
  have hH (ω : Ω) : 0 ≤ H ω := Finset.sum_nonneg fun j _ => hT j ω
  have hH1 (ω : Ω) : H ω ≤ Fintype.card ι := by
    exact (Finset.sum_le_sum fun j _ => hT1 j ω).trans_eq (by simp)
  have hHm : Measurable H := Finset.measurable_sum _ fun j _ => hm j
  have hE : Integrable (fun ω => Real.exp (H ω)) μ :=
    (integrable_const (Real.exp (Fintype.card ι))).mono' (Real.measurable_exp.comp hHm).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => by rw [Real.norm_of_nonneg (Real.exp_nonneg _)]; exact Real.exp_le_exp.mpr (hH1 ω))
  have hB (ω : Ω) : (1+H ω)^u ≤ ((k.factorial:ℝ)*Real.exp 1)*Real.exp (H ω) := by
    have h₁ : 1 ≤ 1+H ω := by linarith [hH ω]
    have HH := Real.rpow_le_rpow_of_exponent_le h₁ hk
    rw [Real.rpow_natCast] at HH
    have Hpow := Real.pow_div_factorial_le_exp (1+H ω) (by linarith : 0 ≤ 1+H ω) k
    have Hpow' := (div_le_iff₀ (by exact_mod_cast Nat.factorial_pos k : (0:ℝ)<k.factorial)).mp Hpow
    rw [Real.exp_add] at Hpow'
    exact HH.trans (by nlinarith only [Hpow'])
  have hm' : Measurable (fun ω => (1+H ω)^u) := (measurable_const.add hHm).pow_const u
  have hI := (hE.const_mul ((k.factorial:ℝ)*Real.exp 1)).mono' hm'.aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω => by rw [Real.norm_of_nonneg (Real.rpow_nonneg (by linarith [hH ω]) _)]; exact hB ω)
  refine ⟨hI,?_⟩
  have HH := integral_mono_ae hI (hE.const_mul ((k.factorial:ℝ)*Real.exp 1)) (Filter.Eventually.of_forall hB)
  rw [integral_const_mul] at HH
  refine HH.trans ?_
  rw [Real.exp_add,← mul_assoc]
  exact mul_le_mul_of_nonneg_left (cross_row_exp μ T hm hind hT hT1 M hM) (by positivity)

#print axioms cross_exp_chord
#print axioms cross_row_exp
#print axioms cross_row_moment
end
end APSS
