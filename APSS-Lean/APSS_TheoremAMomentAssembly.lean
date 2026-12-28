import APSS_AbsorptionManuscript
import APSS_PositiveAll
import APSS_PositiveInfinity
import APSS_WeightedIntegral
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

open Set MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
namespace APSS
noncomputable section
set_option maxHeartbeats 1600000

theorem dualTest_power_eq {m n : ℕ} (A : Fin m → Fin n → ℝ) (y : Fin m → ℝ)
    {s : ℝ} (hs : 0 < s) :
    (matrixDualTest s A y)^s = ∑ j, (∑ i, (y i*A i j)^2)^(s/2) := by
  unfold matrixDualTest
  rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hs.ne', Real.rpow_one]

theorem dualSup_upper_of_test_power {m n : ℕ} (A : Fin m → Fin n → ℝ)
    {s t C : ℝ} (hs : 0 < s) (ht : 0 < t) (hC : 0 ≤ C)
    (H : ∀ y : MatrixTestBall m t, (matrixDualTest s A y.val)^s ≤ C^s) :
    matrixDualSup s t A ≤ C := by
  letI : Nonempty (MatrixTestBall m t) := ⟨matrixTestZero m t ht⟩
  unfold matrixDualSup
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨y,rfl⟩
  exact (Real.rpow_le_rpow_iff (matrixDualTest_nonneg s A y.val) hC hs).mp (H y)

theorem dualSup_power_of_positive_factor {m n : ℕ} [Nonempty (Fin n)] [Nonempty (Fin m)]
    (A : Fin m → Fin n → ℝ) {s t r c : ℝ}
    (hs : 0 < s) (ht : 2 < t) (hst : s < t) (hr : 0 < r)
    (hc : 1 ≤ c) (hsc : s/2 ≤ c)
    (hh : (r/2).HolderTriple (t/2) c) :
    ∃ π : Fin n → Fin m → ℝ, (∀ j i, 0 ≤ π j i) ∧ (∑ j, ∑ i, π j i = 1) ∧
      ∀ Z : Fin m → Fin n → ℝ,
      (matrixDualSup s t (fun i j => A i j*Z i j))^r ≤
        (matrixDualSup s t A)^r * (∑ j, ∑ i, π j i*|Z i j|^r) := by
  obtain ⟨M,hM,⟨x,hx,hxn,hxo⟩,hbound,π,hπ,hπn,hfac⟩ :=
    positive_factor_all (fun j i => (A i j)^2) (t/2) (r/2) (s/2) c
      (by linarith) (by positivity) (by linarith) hc hsc hh (fun _ _ => sq_nonneg _)
  let y : Fin m → ℝ := fun i => Real.sqrt (x i)
  have hy : ∑ i, |y i|^t = 1 := by
    simp_rw [y, abs_of_nonneg (Real.sqrt_nonneg _),Real.sqrt_eq_rpow,
      ← Real.rpow_mul (hx _), show (1/2:ℝ)*t = t/2 by ring]
    exact hxn
  let Y : MatrixTestBall m t := ⟨y,hy.le⟩
  have hMy : M = (matrixDualTest s A y)^s := by
    rw [dualTest_power_eq A y hs,← hxo]
    apply Finset.sum_congr rfl
    intro j _
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_pow, Real.sq_sqrt (hx i)]
    ring
  have hMD : M ≤ (matrixDualSup s t A)^s := by
    rw [hMy]
    exact Real.rpow_le_rpow (matrixDualTest_nonneg s A y)
      (le_csSup (matrixDualSup_bdd hs (by linarith) A) ⟨Y,rfl⟩) hs.le
  refine ⟨π,hπ,hπn,?_⟩
  intro Z
  let S := ∑ j, ∑ i, π j i * |Z i j|^r
  have hS : 0 ≤ S := Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun i _ => mul_nonneg (hπ j i) (Real.rpow_nonneg (abs_nonneg _) _)
  have hD : 0 ≤ matrixDualSup s t A := matrixDualSup_nonneg hs (by linarith) A
  have H : matrixDualSup s t (fun i j => A i j*Z i j) ≤
      matrixDualSup s t A*S^(1/r) := by
    apply dualSup_upper_of_test_power _ hs (by linarith) (by positivity)
    intro z
    have HF := hfac (fun j i => (Z i j)^2) (fun i => (z.val i)^2)
    have hsumn : ∑ i, |(z.val i)^2|^(t/2) ≤ 1 := by
      simpa only [abs_pow,← Real.rpow_two (|z.val _|),
        ← Real.rpow_mul (abs_nonneg _),show (2:ℝ)*(t/2)=t by ring] using z.property
    have hqsum : (∑ i, |(z.val i)^2|^(t/2))^(s/t) ≤ 1 := by
      simpa only [Real.one_rpow] using Real.rpow_le_rpow (by positivity) hsumn (div_nonneg hs.le (by linarith) : 0 ≤ s/t)
    have hL : (∑ j, |∑ i, A i j ^ 2 * Z i j ^ 2 * z.val i ^ 2|^(s/2)) =
        (matrixDualTest s (fun i j => A i j*Z i j) z.val)^s := by
      rw [dualTest_power_eq _ _ hs]
      apply Finset.sum_congr rfl
      intro j _
      rw [abs_of_nonneg (by positivity)]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      ring
    have hS' : (∑ j, ∑ i, π j i*|Z i j ^ 2|^(r/2)) = S := by
      dsimp [S]
      simp_rw [abs_pow,← Real.rpow_two (|Z _ _|), ← Real.rpow_mul (abs_nonneg _),
        show (2:ℝ)*(r/2)=r by ring]
    rw [hL,hS',show s/2/(r/2)=s/r by ring,show s/2/(t/2)=s/t by ring] at HF
    calc
      _ ≤ M*S^(s/r)*(∑ i, |z.val i^2|^(t/2))^(s/t) := HF
      _ ≤ M*S^(s/r) := mul_le_of_le_one_right (by positivity) hqsum
      _ ≤ (matrixDualSup s t A)^s*S^(s/r) := mul_le_mul_of_nonneg_right hMD (by positivity)
      _ = _ := by rw [Real.mul_rpow hD (by positivity),← Real.rpow_mul hS,show 1/r*s=s/r by ring]
  have H' := Real.rpow_le_rpow (matrixDualSup_nonneg hs (by linarith : 0 < t) _) H hr.le
  rw [Real.mul_rpow hD (by positivity),← Real.rpow_mul hS,one_div_mul_cancel hr.ne',Real.rpow_one] at H'
  exact H'

/-- The positive factor controls the L^r norm of the dual square-function of
entrywise multipliers directly, without independence. -/
theorem dualSup_multiplier_moment {Ω : Type*} [MeasurableSpace Ω]
    {m n : ℕ} [Nonempty (Fin m)] [Nonempty (Fin n)]
    (μ : Measure Ω) (A : Fin m → Fin n → ℝ) (Z : Fin m → Fin n → Ω → ℝ)
    {s t r c K : ℝ} (hs : 1 ≤ s) (ht : 2 < t) (hst : s < t) (hr : 0 < r)
    (hc : 1 ≤ c) (hsc : s/2 ≤ c) (hh : (r/2).HolderTriple (t/2) c)
    (hK : 0 ≤ K) (hm : ∀ i j, Measurable (Z i j))
    (hi : ∀ i j, Integrable (fun ω => |Z i j ω|^r) μ)
    (hZ : ∀ i j, (∫ ω, |Z i j ω|^r ∂μ) ≤ K^r) :
    lpNorm (fun ω => matrixDualSup s t (fun i j => A i j*Z i j ω)) (ENNReal.ofReal r) μ
      ≤ matrixDualSup s t A*K := by
  have hD := matrixDualSup_nonneg (by linarith : 0 < s) (by linarith : 0 < t) A
  have hX (i : Fin m) (j : Fin n) : Measurable (fun ω => A i j*Z i j ω) :=
    measurable_const.mul (hm i j)
  have hiX (i : Fin m) (j : Fin n) : Integrable (fun ω => |A i j*Z i j ω|^r) μ := by
    simpa only [abs_mul,Real.mul_rpow (abs_nonneg _) (abs_nonneg _)] using (hi i j).const_mul (|A i j|^r)
  have hI := matrixDualSup_moment_integrable hs (by linarith : 0 < t) hr μ _ hX hiX
  have hmeas := matrixDualSup_measurable (by linarith : 0 < s) (by linarith : 0 < t) _ hX
  obtain ⟨π,hπ,hπn,hfac⟩ := dualSup_power_of_positive_factor A
    (by linarith : 0 < s) ht hst hr hc hsc hh
  let P : Fin n × Fin m → ℝ := fun ji => π ji.1 ji.2
  have hPn : ∑ ji, P ji = 1 := by simpa only [P,Fintype.sum_prod_type] using hπn
  have H := integral_of_weighted_bound μ P
    (fun ω => (matrixDualSup s t (fun i j => A i j*Z i j ω))^r)
    (fun ji ω => |Z ji.2 ji.1 ω|^r)
    ((matrixDualSup s t A)^r) (K^r) (by positivity)
    (fun ji => hπ _ _) hPn hI (fun ji => hi _ _)
    (Filter.Eventually.of_forall fun ω => by
      simpa only [P,Fintype.sum_prod_type] using hfac (fun i j => Z i j ω))
    (fun ji => hZ _ _)
  rw [lpNorm_eq_integral_norm_rpow_toReal (ENNReal.ofReal_ne_zero_iff.mpr hr)
    ENNReal.ofReal_ne_top hmeas.aestronglyMeasurable,ENNReal.toReal_ofReal hr.le]
  simp_rw [Real.norm_of_nonneg (matrixDualSup_nonneg (by linarith : 0 < s) (by linarith : 0 < t) _)]
  have H' := Real.rpow_le_rpow (integral_nonneg fun _ => Real.rpow_nonneg
    (matrixDualSup_nonneg (by linarith : 0 < s) (by linarith : 0 < t) _) _) H (div_nonneg zero_le_one hr.le)
  rw [← Real.mul_rpow hD hK,← Real.rpow_mul (mul_nonneg hD hK),
    mul_one_div_cancel hr.ne',Real.rpow_one] at H'
  simpa only [one_div] using H'

/-- Matrix scaling bound for the deterministic square function. -/
theorem dualSup_matrix_scale_le {m n : ℕ} (A : Fin m → Fin n → ℝ) {s t K : ℝ}
    (hs : 0 < s) (ht : 0 < t) (hK : 0 ≤ K) :
    matrixDualSup s t (fun i j => K*A i j) ≤ K*matrixDualSup s t A := by
  have hD := matrixDualSup_nonneg hs ht A
  apply dualSup_upper_of_test_power _ hs ht (mul_nonneg hK hD)
  intro y
  have HE : matrixDualTest s (fun i j => K*A i j) y.val =
      matrixDualTest s A (fun i => K*y.val i) := by
    unfold matrixDualTest
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [HE,matrixDualTest_scale hs A y.val K hK,Real.mul_rpow hK (matrixDualTest_nonneg s A y.val),
    Real.mul_rpow hK hD]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (matrixDualTest_nonneg s A y.val)
    (le_csSup (matrixDualSup_bdd hs ht A) ⟨y,rfl⟩) hs.le) (by positivity)

/-- The multiplier square-function bound and the absorption theorem together
give the moment estimate whenever the finite-exponent factorization applies.
The variance hypothesis is displayed separately here. -/
theorem theoremA_finite_factor_assembly {p q c : ℝ}
    (hq : 1 < q) (hqp : q < p) (hq2 : q < 2)
    (ht : 2 < q/(q-1)) (hst : p/(p-1) < q/(q-1))
    (hc : 1 ≤ c) (hsc : (p/(p-1))/2 ≤ c)
    (hh : (absorptionExponent p q/2).HolderTriple ((q/(q-1))/2) c) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (m n : ℕ) [Nonempty (Fin m)] [Nonempty (Fin n)]
      (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (A : Fin m → Fin n → ℝ) (Z : Fin m → Fin n → Ω → ℝ) (K : ℝ),
    0 ≤ K →
    (∀ i j, Measurable (Z i j)) →
    iIndepFun (fun (ij : Fin m × Fin n) ω => A ij.1 ij.2*Z ij.1 ij.2 ω) μ →
    (∀ i j, Integrable (fun ω => |Z i j ω|^(absorptionExponent p q)) μ) →
    (∀ i j, (∫ ω, |Z i j ω|^(absorptionExponent p q) ∂μ) ≤ K^(absorptionExponent p q)) →
    (∀ i j, (∫ ω, A i j*Z i j ω ∂μ) = 0) →
    (∀ i j, (∫ ω, (A i j*Z i j ω)^2 ∂μ) ≤ (K*A i j)^2) →
    lpNorm (fun ω => matrixOperator p q (fun i j => A i j*Z i j ω)) (ENNReal.ofReal (absorptionExponent p q)) μ ≤
      C*K*(matrixDOne p q A+matrixDualSup (p/(p-1)) (q/(q-1)) A) := by
  obtain ⟨C,hC,H⟩ := matrix_absorption_manuscript_finite hq hqp hq2
  let r := absorptionExponent p q
  have hr : 0 < r := (by norm_num : (0:ℝ) < 2).trans_le (le_max_left _ _)
  have hp1 := hq.trans hqp
  have hps := (Real.holderConjugate_iff_eq_conjExponent hp1).2
    (rfl : p/(p-1)=p/(p-1))
  have hqt := (Real.holderConjugate_iff_eq_conjExponent hq).2
    (rfl : q/(q-1)=q/(q-1))
  refine ⟨2^(1/q)+C,by positivity,?_⟩
  intro m n _ _ Ω _ μ _ A Z K hK hm hind hi hZ hcenter hvar
  have hiX (i : Fin m) (j : Fin n) : Integrable (fun ω => |A i j*Z i j ω|^r) μ := by
    simpa only [abs_mul,Real.mul_rpow (abs_nonneg _) (abs_nonneg _)] using (hi i j).const_mul (|A i j|^r)
  have Habs := H m n Ω μ (fun i j ω => A i j*Z i j ω) (fun i j => K*A i j)
    (fun i j => measurable_const.mul (hm i j)) hind hiX hcenter hvar
  have Hd := dualSup_multiplier_moment μ A Z hps.symm.lt.le ht hst hr hc hsc hh hK hm hi hZ
  have HS : matrixDOne p q (fun i j => K*A i j) ≤ K*matrixDOne p q A :=
    dualSup_matrix_scale_le (fun j i => A i j) (show 0 < q by linarith) (show 0 < p by linarith) hK
  have hD1 := matrixDOne_nonneg (show 0 < p by linarith) (show 0 < q by linarith) A
  have hD2 := matrixDualSup_nonneg hps.right_pos hqt.right_pos A
  refine Habs.trans ?_
  calc
    _ ≤ 2^(1/q)*(K*matrixDOne p q A)+C*(matrixDualSup (p/(p-1)) (q/(q-1)) A*K) :=
      add_le_add (mul_le_mul_of_nonneg_left HS (by positivity)) (mul_le_mul_of_nonneg_left Hd hC)
    _ ≤ _ := by nlinarith [mul_nonneg (mul_nonneg hK hD1) hC,
      mul_nonneg (mul_nonneg hK hD2) (show 0 ≤ (2:ℝ)^(1/q) by positivity)]

#print axioms dualTest_power_eq
#print axioms dualSup_upper_of_test_power
#print axioms dualSup_power_of_positive_factor
#print axioms dualSup_multiplier_moment
#print axioms dualSup_matrix_scale_le
#print axioms theoremA_finite_factor_assembly
end
end APSS
