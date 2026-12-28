import APSS_TheoremACrossZeroRemoval

open Set MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal Topology
namespace APSS
noncomputable section
set_option maxHeartbeats 1800000

/-- The crossing square-function estimate with arbitrary scale K≥0 and
arbitrary coefficient matrices (including zero rows/columns). -/
theorem cross_dual_moment_all {p q : ℝ} (hq : 1 < q) (hq2 : q < 2) (hp : 2 < p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (m n : ℕ) [Nonempty (Fin m)] [Nonempty (Fin n)]
      (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (A : Fin m → Fin n → ℝ) (Z : Fin m → Fin n → Ω → ℝ) (K : ℝ),
    0 ≤ K →
    (∀ i j, Measurable (Z i j)) →
    iIndepFun (fun ij : Fin m × Fin n => Z ij.1 ij.2) μ →
    (∀ i j, Integrable (fun ω => |Z i j ω|^(absorptionExponent p q)) μ) →
    (∀ i j, (∫ ω, |Z i j ω|^(absorptionExponent p q) ∂μ) ≤ K^(absorptionExponent p q)) →
    lpNorm (fun ω => matrixDualSup (p/(p-1)) (q/(q-1)) (fun i j => A i j*Z i j ω))
      (ENNReal.ofReal (absorptionExponent p q)) μ ≤
      C*K*(matrixDOne p q A + matrixDualSup (p/(p-1)) (q/(q-1)) A) := by
  obtain ⟨C,hC,HC⟩ := cross_normalized_dual_moment_all hq hq2 hp
  let s := p/(p-1)
  let t := q/(q-1)
  let r := absorptionExponent p q
  have hs : 0 < s := div_pos (by linarith : 0 < p) (by linarith : 0 < p-1)
  have ht : 0 < t := div_pos (by linarith : 0 < q) (by linarith : 0 < q-1)
  have hr : 0 < r := (by norm_num : (0:ℝ)<2).trans_le (le_max_left _ _)
  refine ⟨C,hC,?_⟩
  intro m n _ _ Ω _ μ _ A Z K hK hm hind hi hZ
  let G : ℝ → ℝ := fun ε => C*(K+ε)*(matrixDOne p q A+matrixDualSup s t A)
  have hGcont : Continuous G := (continuous_const.mul (continuous_const.add continuous_id)).mul continuous_const
  have hG0 : G 0 = C*K*(matrixDOne p q A+matrixDualSup s t A) := by simp [G]
  rw [← hG0]
  apply ge_of_tendsto (hGcont.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0))
  filter_upwards [self_mem_nhdsWithin] with ε hε
  let lam := K+ε
  have hε0 : 0 < ε := hε
  have hlam : 0 < lam := add_pos_of_nonneg_of_pos hK hε0
  let B : Fin m → Fin n → ℝ := fun i j => lam*A i j
  let V : Fin m → Fin n → Ω → ℝ := fun i j ω => Z i j ω/lam
  have hmV (i : Fin m) (j : Fin n) : Measurable (V i j) := (hm i j).div_const _
  have hindV : iIndepFun (fun ij : Fin m × Fin n => V ij.1 ij.2) μ :=
    hind.comp (fun _ x => x/lam) (fun _ => measurable_id.div_const _)
  have hiV (i : Fin m) (j : Fin n) : Integrable (fun ω => |V i j ω|^r) μ := by
    simp_rw [V,abs_div,abs_of_pos hlam,Real.div_rpow (abs_nonneg _) hlam.le]
    exact (hi i j).div_const _
  have hV (i : Fin m) (j : Fin n) : (∫ ω, |V i j ω|^r ∂μ) ≤ 1 := by
    simp_rw [V,abs_div,abs_of_pos hlam,Real.div_rpow (abs_nonneg _) hlam.le]
    rw [integral_div]
    apply (div_le_one (Real.rpow_pos_of_pos hlam r)).2
    exact (hZ i j).trans (Real.rpow_le_rpow hK (by dsimp [lam]; linarith) hr.le)
  have H := HC m n Ω μ B V hmV hindV hiV hV
  have HE : (fun ω => matrixDualSup s t (fun i j => B i j*V i j ω)) =
      (fun ω => matrixDualSup s t (fun i j => A i j*Z i j ω)) := by
    funext ω
    congr 1
    funext i j
    dsimp [B,V]
    field_simp [hlam.ne']
  rw [HE] at H
  have hD1 : matrixDOne p q B ≤ lam*matrixDOne p q A :=
    dualSup_matrix_scale_le (fun j i => A i j) (by linarith : 0 < q) (by linarith : 0 < p) hlam.le
  have hD2 : matrixDualSup s t B ≤ lam*matrixDualSup s t A :=
    dualSup_matrix_scale_le A hs ht hlam.le
  refine H.trans ?_
  calc
    _ ≤ C*(lam*matrixDOne p q A+lam*matrixDualSup s t A) :=
      mul_le_mul_of_nonneg_left (add_le_add hD1 hD2) hC
    _ = G ε := by dsimp [G,lam]; ring

/-- Theorem A in the full crossing regime 1<q<2<p<∞, for independent centered
multipliers with only their r-th absolute moment bounded. The exponent
r=max(2,(1/q−1/p)⁻¹) is precisely the manuscript exponent. -/
theorem theoremA_cross {p q : ℝ} (hq : 1 < q) (hq2 : q < 2) (hp : 2 < p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (m n : ℕ) [Nonempty (Fin m)] [Nonempty (Fin n)]
      (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (A : Fin m → Fin n → ℝ) (Z : Fin m → Fin n → Ω → ℝ) (K : ℝ),
    0 ≤ K →
    (∀ i j, Measurable (Z i j)) →
    iIndepFun (fun ij : Fin m × Fin n => Z ij.1 ij.2) μ →
    (∀ i j, Integrable (fun ω => |Z i j ω|^(absorptionExponent p q)) μ) →
    (∀ i j, (∫ ω, |Z i j ω|^(absorptionExponent p q) ∂μ) ≤ K^(absorptionExponent p q)) →
    (∀ i j, (∫ ω, Z i j ω ∂μ) = 0) →
    lpNorm (fun ω => matrixOperator p q (fun i j => A i j*Z i j ω))
      (ENNReal.ofReal (absorptionExponent p q)) μ ≤
      C*K*(matrixDOne p q A + matrixDualSup (p/(p-1)) (q/(q-1)) A) := by
  obtain ⟨C,hC,H⟩ := matrix_absorption_manuscript_finite hq (hq2.trans hp) hq2
  obtain ⟨D,hD,HD⟩ := cross_dual_moment_all hq hq2 hp
  let r := absorptionExponent p q
  have hr : 2 ≤ r := le_max_left _ _
  refine ⟨2^(1/q)+C*D,by positivity,?_⟩
  intro m n _ _ Ω _ μ _ A Z K hK hm hind hi hZ hc
  have hindA : iIndepFun (fun (ij : Fin m × Fin n) ω => A ij.1 ij.2*Z ij.1 ij.2 ω) μ :=
    hind.comp (fun ij x => A ij.1 ij.2*x) (fun _ => measurable_const.mul measurable_id)
  have hmA (i : Fin m) (j : Fin n) : Measurable (fun ω => A i j*Z i j ω) :=
    measurable_const.mul (hm i j)
  have hiA (i : Fin m) (j : Fin n) : Integrable (fun ω => |A i j*Z i j ω|^r) μ := by
    simpa only [abs_mul,Real.mul_rpow (abs_nonneg _) (abs_nonneg _)] using (hi i j).const_mul (|A i j|^r)
  have hcA (i : Fin m) (j : Fin n) : (∫ ω, A i j*Z i j ω ∂μ) = 0 := by
    rw [integral_const_mul,hc i j,mul_zero]
  have hvar (i : Fin m) (j : Fin n) : (∫ ω, (A i j*Z i j ω)^2 ∂μ) ≤ (K*A i j)^2 := by
    have Hv := theoremA_variance_from_moment μ (Z i j) hr hK (hm i j) (hi i j) (hZ i j)
    simp_rw [mul_pow,integral_const_mul]
    calc
      _ ≤ (A i j)^2*K^2 := mul_le_mul_of_nonneg_left Hv (sq_nonneg _)
      _ = _ := mul_comm _ _
  have Habs := H m n Ω μ (fun i j ω => A i j*Z i j ω) (fun i j => K*A i j)
    hmA hindA hiA hcA hvar
  have Hd := HD m n Ω μ A Z K hK hm hind hi hZ
  have HS : matrixDOne p q (fun i j => K*A i j) ≤ K*matrixDOne p q A :=
    dualSup_matrix_scale_le (fun j i => A i j) (by linarith : 0 < q) (by linarith : 0 < p) hK
  have hD1 := matrixDOne_nonneg (show 0 < p by linarith) (show 0 < q by linarith) A
  have hD2 := matrixDualSup_nonneg (div_pos (by linarith : 0 < p) (by linarith : 0 < p-1)) (div_pos (by linarith : 0 < q) (by linarith : 0 < q-1)) A
  refine Habs.trans ?_
  calc
    _ ≤ 2^(1/q)*(K*matrixDOne p q A)+C*(D*K*(matrixDOne p q A+matrixDualSup (p/(p-1)) (q/(q-1)) A)) :=
      add_le_add (mul_le_mul_of_nonneg_left HS (by positivity)) (mul_le_mul_of_nonneg_left Hd hC)
    _ ≤ _ := by nlinarith [mul_nonneg (mul_nonneg hK hD2) (show 0 ≤ (2:ℝ)^(1/q) by positivity)]

#print axioms cross_dual_moment_all
#print axioms theoremA_cross
end
end APSS
