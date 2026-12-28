import APSS_TheoremAClosedRegime

open Set MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
namespace APSS
noncomputable section
set_option maxHeartbeats 1600000

theorem dualOne_power_of_positive_factor {m n : ℕ} [Nonempty (Fin m)] [Nonempty (Fin n)]
    (A : Fin m → Fin n → ℝ) {s r : ℝ} (hs : 0 < s) (hr : 2 ≤ r) (hsr : s ≤ r) :
    ∃ π : Fin n → Fin m → ℝ, (∀ j i, 0 ≤ π j i) ∧ (∑ j, ∑ i, π j i = 1) ∧
      ∀ Z : Fin m → Fin n → ℝ,
      (matrixDualOne s (fun i j => A i j*Z i j))^r ≤
        (matrixDualOne s A)^r * (∑ j, ∑ i, π j i*|Z i j|^r) := by
  obtain ⟨π,hπ,hπn,hfac⟩ :=
    positive_factor_infty_all (fun j i => (A i j)^2) (s/2) (r/2)
      (by positivity) (by linarith) (by linarith) (fun _ _ => sq_nonneg _)
  refine ⟨π,hπ,hπn,?_⟩
  intro Z
  let S := ∑ j, ∑ i, π j i * |Z i j|^r
  have hS : 0 ≤ S := Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun i _ => mul_nonneg (hπ j i) (Real.rpow_nonneg (abs_nonneg _) _)
  have hD : 0 ≤ matrixDualOne s A := matrixDualTest_nonneg s _ _
  have hDz : 0 ≤ matrixDualOne s (fun i j => A i j*Z i j) := matrixDualTest_nonneg s _ _
  have HF := hfac (fun j i => (Z i j)^2) (fun _ => 1) (fun i => by norm_num)
  have hL : (∑ j, |∑ i, A i j ^ 2 * Z i j ^ 2 * 1|^(s/2)) =
      (matrixDualOne s (fun i j => A i j*Z i j))^s := by
    rw [matrixDualOne,dualTest_power_eq _ _ hs]
    apply Finset.sum_congr rfl
    intro j _
    rw [abs_of_nonneg (by positivity)]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hM : (∑ j, (∑ i, A i j ^ 2)^(s/2)) = (matrixDualOne s A)^s := by
    rw [matrixDualOne,dualTest_power_eq _ _ hs]
    simp
  have hS' : (∑ j, ∑ i, π j i*|Z i j ^ 2|^(r/2)) = S := by
    dsimp [S]
    simp_rw [abs_pow,← Real.rpow_two (|Z _ _|), ← Real.rpow_mul (abs_nonneg _),
      show (2:ℝ)*(r/2)=r by ring]
  rw [hL,hM,hS',show s/2/(r/2)=s/r by ring] at HF
  have H : matrixDualOne s (fun i j => A i j*Z i j) ≤ matrixDualOne s A*S^(1/r) := by
    apply (Real.rpow_le_rpow_iff hDz (by positivity) hs).mp
    rw [Real.mul_rpow hD (by positivity),← Real.rpow_mul hS,show 1/r*s=s/r by ring]
    exact HF
  have H' := Real.rpow_le_rpow hDz H (by linarith : 0 ≤ r)
  rw [Real.mul_rpow hD (by positivity),← Real.rpow_mul hS,one_div_mul_cancel (by linarith : r ≠ 0),Real.rpow_one] at H'
  exact H'

theorem dualOne_multiplier_moment {Ω : Type*} [MeasurableSpace Ω]
    {m n : ℕ} [Nonempty (Fin m)] [Nonempty (Fin n)]
    (μ : Measure Ω) (A : Fin m → Fin n → ℝ) (Z : Fin m → Fin n → Ω → ℝ)
    {s r K : ℝ} (hs : 1 ≤ s) (hr : 2 ≤ r) (hsr : s ≤ r)
    (hK : 0 ≤ K) (hm : ∀ i j, Measurable (Z i j))
    (hi : ∀ i j, Integrable (fun ω => |Z i j ω|^r) μ)
    (hZ : ∀ i j, (∫ ω, |Z i j ω|^r ∂μ) ≤ K^r) :
    lpNorm (fun ω => matrixDualOne s (fun i j => A i j*Z i j ω)) (ENNReal.ofReal r) μ
      ≤ matrixDualOne s A*K := by
  have hr0 : 0 < r := by linarith
  have hD : 0 ≤ matrixDualOne s A := matrixDualTest_nonneg s _ _
  have hX (i : Fin m) (j : Fin n) : Measurable (fun ω => A i j*Z i j ω) :=
    measurable_const.mul (hm i j)
  have hiX (i : Fin m) (j : Fin n) : Integrable (fun ω => |A i j*Z i j ω|^r) μ := by
    simpa only [abs_mul,Real.mul_rpow (abs_nonneg _) (abs_nonneg _)] using (hi i j).const_mul (|A i j|^r)
  have hI := matrixDualOne_moment_integrable hs hr0 μ _ hX hiX
  have hmeas := matrixDualOne_measurable (by linarith : 0 < s) _ hX
  obtain ⟨π,hπ,hπn,hfac⟩ := dualOne_power_of_positive_factor A (by linarith : 0 < s) hr hsr
  let P : Fin n × Fin m → ℝ := fun ji => π ji.1 ji.2
  have hPn : ∑ ji, P ji = 1 := by simpa only [P,Fintype.sum_prod_type] using hπn
  have H := integral_of_weighted_bound μ P
    (fun ω => (matrixDualOne s (fun i j => A i j*Z i j ω))^r)
    (fun ji ω => |Z ji.2 ji.1 ω|^r)
    ((matrixDualOne s A)^r) (K^r) (by positivity)
    (fun ji => hπ _ _) hPn hI (fun ji => hi _ _)
    (Filter.Eventually.of_forall fun ω => by
      simpa only [P,Fintype.sum_prod_type] using hfac (fun i j => Z i j ω))
    (fun ji => hZ _ _)
  rw [lpNorm_eq_integral_norm_rpow_toReal (ENNReal.ofReal_ne_zero_iff.mpr hr0)
    ENNReal.ofReal_ne_top hmeas.aestronglyMeasurable,ENNReal.toReal_ofReal hr0.le]
  have hD' (ω : Ω) : 0 ≤ matrixDualOne s (fun i j => A i j*Z i j ω) := matrixDualTest_nonneg s _ _
  simp_rw [Real.norm_of_nonneg (hD' _)]
  have H' := Real.rpow_le_rpow (integral_nonneg fun ω => Real.rpow_nonneg (hD' ω) _) H (div_nonneg zero_le_one hr0.le)
  rw [← Real.mul_rpow hD hK,← Real.rpow_mul (mul_nonneg hD hK),
    mul_one_div_cancel hr0.ne',Real.rpow_one] at H'
  simpa only [one_div] using H'

/-- The finite p, q=1 case of Theorem A. -/
theorem theoremA_qone {p : ℝ} (hp : 1 < p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (m n : ℕ) [Nonempty (Fin m)] [Nonempty (Fin n)]
      (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (A : Fin m → Fin n → ℝ) (Z : Fin m → Fin n → Ω → ℝ) (K : ℝ),
    0 ≤ K →
    (∀ i j, Measurable (Z i j)) →
    iIndepFun (fun ij : Fin m × Fin n => Z ij.1 ij.2) μ →
    (∀ i j, Integrable (fun ω => |Z i j ω|^(absorptionExponent p 1)) μ) →
    (∀ i j, (∫ ω, |Z i j ω|^(absorptionExponent p 1) ∂μ) ≤ K^(absorptionExponent p 1)) →
    (∀ i j, (∫ ω, Z i j ω ∂μ) = 0) →
    lpNorm (fun ω => matrixOperator p 1 (fun i j => A i j*Z i j ω)) (ENNReal.ofReal (absorptionExponent p 1)) μ ≤
      C*K*(matrixDOne p 1 A+matrixDualOne (p/(p-1)) A) := by
  obtain ⟨C,hC,H⟩ := matrix_absorption_manuscript_qone hp
  let r := absorptionExponent p 1
  have hr : 2 ≤ r := le_max_left _ _
  have hps : p.HolderConjugate (p/(p-1)) := (Real.holderConjugate_iff_eq_conjExponent hp).2 rfl
  have hsr : p/(p-1) ≤ r := by
    simpa only [div_one] using absorptionExponent_lower (q := 1) le_rfl hp
  refine ⟨2+C,by positivity,?_⟩
  intro m n _ _ Ω _ μ _ A Z K hK hm hind hi hZ hcenter
  have hindA : iIndepFun (fun (ij : Fin m × Fin n) ω => A ij.1 ij.2*Z ij.1 ij.2 ω) μ :=
    hind.comp (fun ij x => A ij.1 ij.2*x) (fun ij => measurable_const.mul measurable_id)
  have hX (i : Fin m) (j : Fin n) : Measurable (fun ω => A i j*Z i j ω) :=
    measurable_const.mul (hm i j)
  have hiX (i : Fin m) (j : Fin n) : Integrable (fun ω => |A i j*Z i j ω|^r) μ := by
    simpa only [abs_mul,Real.mul_rpow (abs_nonneg _) (abs_nonneg _)] using (hi i j).const_mul (|A i j|^r)
  have hcenterX (i : Fin m) (j : Fin n) : (∫ ω, A i j*Z i j ω ∂μ) = 0 := by
    rw [integral_const_mul,hcenter i j,mul_zero]
  have hvar (i : Fin m) (j : Fin n) : (∫ ω, (A i j*Z i j ω)^2 ∂μ) ≤ (K*A i j)^2 := by
    have Hv := theoremA_variance_from_moment μ (Z i j) hr hK (hm i j) (hi i j) (hZ i j)
    simp_rw [mul_pow,integral_const_mul]
    calc
      _ ≤ (A i j)^2*K^2 := mul_le_mul_of_nonneg_left Hv (sq_nonneg _)
      _ = _ := mul_comm _ _
  have Habs := H m n Ω μ (fun i j ω => A i j*Z i j ω) (fun i j => K*A i j) hX hindA hiX hcenterX hvar
  have Hd := dualOne_multiplier_moment μ A Z hps.symm.lt.le hr hsr hK hm hi hZ
  have HS : matrixDOne p 1 (fun i j => K*A i j) ≤ K*matrixDOne p 1 A :=
    dualSup_matrix_scale_le (fun j i => A i j) (by norm_num : (0:ℝ)<1) hps.left_pos hK
  have hD1 := matrixDOne_nonneg hps.left_pos (by norm_num : (0:ℝ)<1) A
  have hD2 : 0 ≤ matrixDualOne (p/(p-1)) A := matrixDualTest_nonneg _ _ _
  refine Habs.trans ?_
  calc
    _ ≤ 2*(K*matrixDOne p 1 A)+C*(matrixDualOne (p/(p-1)) A*K) :=
      add_le_add (mul_le_mul_of_nonneg_left HS (by norm_num)) (mul_le_mul_of_nonneg_left Hd hC)
    _ ≤ _ := by nlinarith [mul_nonneg (mul_nonneg hK hD1) hC,mul_nonneg hK hD2]

#print axioms dualOne_power_of_positive_factor
#print axioms dualOne_multiplier_moment
#print axioms theoremA_qone
end
end APSS
