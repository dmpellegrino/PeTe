import APSS_TheoremACrossSplit

open Set MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
namespace APSS
noncomputable section
set_option maxHeartbeats 1600000

theorem cross_row_rpow_le_square {ι : Type*} [Fintype ι] (A : ι → ℝ)
    {r : ℝ} (hr : 2 ≤ r) : (∑ j, |A j|^r) ≤ (∑ j, (A j)^2)^(r/2) := by
  have hr0 : 0 < r := by linarith
  have H := sum_rpow_subadditive Finset.univ (fun j => |A j|^r)
    (fun j => Real.rpow_nonneg (abs_nonneg _) _) (by positivity : 0 < 2/r)
    ((div_le_one hr0).2 hr)
  simp_rw [← Real.rpow_mul (abs_nonneg _),show r*(2/r)=2 by field_simp,Real.rpow_two,sq_abs] at H
  have H' := Real.rpow_le_rpow (Real.rpow_nonneg (by positivity : 0 ≤ ∑ j, |A j|^r) _) H (by positivity : 0 ≤ r/2)
  rwa [← Real.rpow_mul (by positivity : 0 ≤ ∑ j, |A j|^r),show 2/r*(r/2)=1 by field_simp,Real.rpow_one] at H'

/-- Heavy row estimate for the normalized multiplier inputs of Theorem A. -/
theorem cross_normalized_heavy_row_bound {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (A ν : ι → ℝ)
    {a s r : ℝ} (ha : 0 < a) (hs : 0 < s) (hsr : s < r) (hr : 2 ≤ r)
    (hν : ∀ j, 0 < ν j) (hA : ∃ j, A j ≠ 0)
    (Z : ι → Ω → ℝ) (hm : ∀ j, Measurable (Z j)) (hind : iIndepFun Z μ)
    (hi : ∀ j, Integrable (fun ω => |Z j ω|^r) μ)
    (hZ : ∀ j, (∫ ω, |Z j ω|^r ∂μ) ≤ 1) (k : ℕ) (hk : r/s-1 ≤ k) :
    let L := Real.sqrt (∑ j,(A j)^2*(ν j)^(-2*a))
    let W := fun j ω => L*(ν j)^a*crossHeavy (A j/(L*(ν j)^a)*Z j ω)
    Integrable (fun ω => (∑ j, |W j ω|^s)^(r/s)) μ ∧
      (∫ ω, (∑ j, |W j ω|^s)^(r/s) ∂μ) ≤
        ((k.factorial:ℝ)*Real.exp (Real.exp 1))*(∑ j, (A j)^2)^(r/2) := by
  dsimp
  let L := Real.sqrt (∑ j,(A j)^2*(ν j)^(-2*a))
  let c := fun j => L*(ν j)^a
  let z := fun j ω => A j/c j*Z j ω
  let f := fun j x => c j*crossHeavy x
  let W := fun j ω => f j (z j ω)
  obtain ⟨hL,hzi,hvar⟩ := cross_normalized_row_variance μ A ν ha hr hν hA Z hm hi hZ
  have hc (j : ι) : 0 < c j := mul_pos hL (Real.rpow_pos_of_pos (hν j) _)
  have hmz (j : ι) : Measurable (z j) := measurable_const.mul (hm j)
  have hindz : iIndepFun z μ := hind.comp (fun j x => A j/c j*x) (fun _ => measurable_const.mul measurable_id)
  have hmf (j : ι) : Measurable (f j) := measurable_const.mul cross_heavy_measurable
  have hcut (j : ι) (x : ℝ) (h : f j x ≠ 0) : 1 ≤ x^2 :=
    (cross_split_scalar x).2.2.2 (by intro hzero; exact h (by simp [f,hzero]))
  have hW (j : ι) (ω : Ω) : |W j ω| ≤ |A j| * |Z j ω| := by
    dsimp [W,f]
    rw [abs_mul,abs_of_pos (hc j)]
    calc
      _ ≤ c j* |z j ω| := mul_le_mul_of_nonneg_left (cross_split_scalar _).2.2.1 (hc j).le
      _ = _ := by
        rw [← abs_of_pos (hc j),← abs_mul]
        simp only [z]
        rw [show c j*(A j/c j*Z j ω)=A j*Z j ω by field_simp [(hc j).ne'],abs_mul]
  have hP (j : ι) (ω : Ω) : |W j ω|^r ≤ |A j|^r* |Z j ω|^r := by
    rw [← Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
    exact Real.rpow_le_rpow (abs_nonneg _) (hW j ω) (by linarith)
  have hWI (j : ι) : Integrable (fun ω => |W j ω|^r) μ :=
    ((hi j).const_mul (|A j|^r)).mono'
      ((continuous_abs.measurable.comp ((hmf j).comp (hmz j))).pow_const r).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => by rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]; exact hP j ω)
  have hWM (j : ι) : (∫ ω, |W j ω|^r ∂μ) ≤ |A j|^r := by
    have H := integral_mono_ae (hWI j) ((hi j).const_mul (|A j|^r)) (Filter.Eventually.of_forall (hP j))
    rw [integral_const_mul] at H
    exact H.trans ((mul_le_mul_of_nonneg_left (hZ j) (Real.rpow_nonneg (abs_nonneg _) _)).trans_eq (mul_one _))
  have H := cross_heavy_row_complete μ z hmz hindz hzi hvar f hmf hcut hs hsr k hk hWI
  refine ⟨H.1,H.2.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))⟩
  exact (Finset.sum_le_sum fun j _ => hWM j).trans (cross_row_rpow_le_square A hr)

#print axioms cross_row_rpow_le_square
#print axioms cross_normalized_heavy_row_bound
end
end APSS
