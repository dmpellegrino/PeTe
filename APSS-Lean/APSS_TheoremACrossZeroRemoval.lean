import APSS_TheoremACrossMatrixMoment

open Set MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal Topology
namespace APSS
noncomputable section
set_option maxHeartbeats 1600000

theorem cross_dualSup_abs_mono {m n : ℕ} {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (A B : Fin m → Fin n → ℝ) (h : ∀ i j, |A i j| ≤ |B i j|) :
    matrixDualSup s t A ≤ matrixDualSup s t B := by
  letI : Nonempty (MatrixTestBall m t) := ⟨matrixTestZero m t ht⟩
  unfold matrixDualSup
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨y,rfl⟩
  refine le_trans ?_ (le_csSup (matrixDualSup_bdd hs ht B) (Set.mem_range_self y))
  unfold matrixDualTest
  apply Real.rpow_le_rpow (by positivity) _ (by positivity)
  apply Finset.sum_le_sum
  intro j _
  apply Real.rpow_le_rpow (by positivity) _ (by positivity)
  apply Finset.sum_le_sum
  intro i _
  apply sq_le_sq.mpr
  simp only [abs_mul]
  exact mul_le_mul_of_nonneg_left (h i j) (abs_nonneg _)

theorem cross_dualSup_abs_eq {m n : ℕ} {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (A : Fin m → Fin n → ℝ) :
    matrixDualSup s t (fun i j => |A i j|) = matrixDualSup s t A :=
  le_antisymm (cross_dualSup_abs_mono hs ht _ _ (fun i j => by simp))
    (cross_dualSup_abs_mono hs ht _ _ (fun i j => by simp))

/-- Zero rows and columns are removed without resizing: add ε to the
entrywise absolute matrix, then use monotonicity and continuity as ε↓0. -/
theorem cross_normalized_dual_moment_all {p q : ℝ} (hq : 1 < q) (hq2 : q < 2) (hp : 2 < p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (m n : ℕ) [Nonempty (Fin m)] [Nonempty (Fin n)]
      (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (A : Fin m → Fin n → ℝ) (Z : Fin m → Fin n → Ω → ℝ),
    (∀ i j, Measurable (Z i j)) →
    iIndepFun (fun ij : Fin m × Fin n => Z ij.1 ij.2) μ →
    (∀ i j, Integrable (fun ω => |Z i j ω|^(absorptionExponent p q)) μ) →
    (∀ i j, (∫ ω, |Z i j ω|^(absorptionExponent p q) ∂μ) ≤ 1) →
    lpNorm (fun ω => matrixDualSup (p/(p-1)) (q/(q-1)) (fun i j => A i j*Z i j ω))
      (ENNReal.ofReal (absorptionExponent p q)) μ ≤
      C*(matrixDOne p q A + matrixDualSup (p/(p-1)) (q/(q-1)) A) := by
  obtain ⟨C,hC,HC⟩ := cross_normalized_dual_moment hq hq2 hp
  let s := p/(p-1)
  let t := q/(q-1)
  let r := absorptionExponent p q
  have hs : 1 ≤ s := (le_div_iff₀ (by linarith : 0 < p-1)).2 (by linarith)
  have hs0 : 0 < s := by linarith
  have ht : 0 < t := div_pos (by linarith) (by linarith)
  have hr : 0 < r := (by norm_num : (0:ℝ)<2).trans_le (le_max_left _ _)
  refine ⟨C,hC,?_⟩
  intro m n _ _ Ω _ μ _ A Z hm hind hi hZ
  let B : ℝ → Fin m → Fin n → ℝ := fun ε i j => |A i j|+ε
  let G : ℝ → ℝ := fun ε => C*(matrixDOne p q (B ε)+matrixDualSup s t (B ε))
  have hGcont : Continuous G := by
    have hBcont : Continuous B := continuous_pi fun i => continuous_pi fun j => continuous_const.add continuous_id
    have hBTcont : Continuous (fun ε j i => B ε i j) :=
      continuous_pi fun j => continuous_pi fun i => continuous_const.add continuous_id
    exact continuous_const.mul
      (((matrixDualSup_continuous (by linarith : 0<q) (by linarith : 0<p)).comp hBTcont).add
        ((matrixDualSup_continuous hs0 ht).comp hBcont))
  have hG0 : G 0 = C*(matrixDOne p q A+matrixDualSup s t A) := by
    simp only [G,B,add_zero,matrixDOne,cross_dualSup_abs_eq hs0 ht,
      cross_dualSup_abs_eq (show 0<q by linarith) (show 0<p by linarith)]
  rw [← hG0]
  apply ge_of_tendsto (hGcont.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0))
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε0 : 0 < ε := hε
  have hB (i : Fin m) (j : Fin n) : 0 < B ε i j := add_pos_of_nonneg_of_pos (abs_nonneg _) hε0
  have hrow (i : Fin m) : ∃ j, B ε i j ≠ 0 := ⟨Classical.choice inferInstance,(hB i _).ne'⟩
  have hcol (j : Fin n) : ∃ i, B ε i j ≠ 0 := ⟨Classical.choice inferInstance,(hB _ j).ne'⟩
  have hb := HC m n Ω μ (B ε) Z hrow hcol hm hind hi hZ
  have hX (i : Fin m) (j : Fin n) : Measurable (fun ω => B ε i j*Z i j ω) :=
    measurable_const.mul (hm i j)
  have hiX (i : Fin m) (j : Fin n) : Integrable (fun ω => |B ε i j*Z i j ω|^r) μ := by
    simpa only [abs_mul,Real.mul_rpow (abs_nonneg _) (abs_nonneg _)] using (hi i j).const_mul (|B ε i j|^r)
  have hBmem := memLp_of_nonneg_power_integrable μ _ r hr
    (matrixDualSup_measurable hs0 ht _ hX) (fun _ => matrixDualSup_nonneg hs0 ht _)
    (matrixDualSup_moment_integrable hs ht hr μ _ hX hiX)
  have H := lpNorm_mono_real hBmem (f := fun ω => matrixDualSup s t (fun i j => A i j*Z i j ω)) (fun ω => by
    rw [Real.norm_of_nonneg (matrixDualSup_nonneg hs0 ht _)]
    apply cross_dualSup_abs_mono hs0 ht _ _
    intro i j
    rw [abs_mul,abs_mul,abs_of_pos (hB i j)]
    exact mul_le_mul_of_nonneg_right (by dsimp [B]; linarith) (abs_nonneg _))
  exact H.trans hb

#print axioms cross_dualSup_abs_mono
#print axioms cross_dualSup_abs_eq
#print axioms cross_normalized_dual_moment_all
end
end APSS
