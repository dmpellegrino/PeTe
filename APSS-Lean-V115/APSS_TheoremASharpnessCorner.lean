import APSS_TheoremASharpnessQOne
import APSS_MatrixAbsorptionInfinity
open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators
namespace APSS
noncomputable section
theorem sharp_sparse_cube_lower {n : ℕ} {a ρ : ℝ} (h₀ : 0 ≤ ρ) (h₁ : ρ ≤ 1) :
    (n:ℝ)*((n:ℝ)*ρ*(1-ρ)^(n-1))*|a| ≤
      (∫ ω, matrixCubeOperator (fun i j => sharpSparseValue a (ω (i,j)))
        ∂(sharpSparseProduct (Fin n × Fin n) ρ h₀ h₁)) := by
  classical
  let S (i : Fin n) : Finset (Fin n × Fin n) := Finset.univ.map
    ⟨fun j => (i,j),fun _ _ h => congrArg Prod.snd h⟩
  let E (i : Fin n) : Set ((Fin n × Fin n) → Fin 3) := ⋃ j ∈ S i, sharpSparseOneEvent (S i) j
  let μ := sharpSparseProduct (Fin n × Fin n) ρ h₀ h₁
  let f : ((Fin n × Fin n) → Fin 3) → ℝ := fun ω =>
    matrixCubeOperator (fun i j => sharpSparseValue a (ω (i,j)))
  have hS (i : Fin n) : (S i).card = n := by simp [S]
  let c := |a|
  let g (i : Fin n) := (E i).indicator (fun _ : (Fin n × Fin n) → Fin 3 => c)
  have hpoint (ω : (Fin n × Fin n) → Fin 3) :
      ∑ i, g i ω ≤ f ω := by
    let T : Finset (Fin n) := Finset.univ.filter fun i => ω ∈ E i
    have hT : ∑ i, g i ω = (T.card:ℝ)*c := by
      simp only [g, Set.indicator_apply]
      rw [← Finset.sum_filter]
      simp [T,nsmul_eq_mul]
    rw [hT]
    have Hcube : (∑ i, |∑ j, sharpSparseValue a (ω (i,j))|) ≤ f ω := by
      let x : MatrixCube n := ⟨fun _ => 1, by simp⟩
      have H := le_csSup (matrixCubeOperator_bdd (fun i j => sharpSparseValue a (ω (i,j))))
        (Set.mem_range_self (f := fun x : MatrixCube n => matrixTotalTest 1 (fun i j => sharpSparseValue a (ω (i,j))) x.val) x)
      simpa [f,matrixCubeOperator,matrixTotalTest,matrixRowPower,x] using H
    refine le_trans ?_ Hcube
    have hN : (T.card:ℝ)*c = ∑ _i ∈ T, c := by simp [nsmul_eq_mul]
    rw [hN]
    refine le_trans (Finset.sum_le_sum ?_) (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ T) (fun i _ _ => abs_nonneg _))
    intro i hi
    have hω : ω ∈ E i := (Finset.mem_filter.mp hi).2
    simp only [E, Set.mem_iUnion] at hω
    obtain ⟨ij,hij,hω⟩ := hω
    obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hij
    have hj : (i,j) ∈ S i := Finset.mem_map.mpr ⟨j,Finset.mem_univ _,rfl⟩
    have Hhit : ω (i,j) ∈ sharpSparseHit := by simpa using hω (i,j) hj
    have hsingle : (∑ k, sharpSparseValue a (ω (i,k))) = sharpSparseValue a (ω (i,j)) := by
      rw [Finset.sum_eq_single j]
      · intro k _ hk
        have Hmem : (i,k) ∈ S i := Finset.mem_map.mpr ⟨k,Finset.mem_univ _,rfl⟩
        have Hmiss := hω (i,k) Hmem
        have Hne : (i,k) ≠ (i,j) := fun h => hk (congrArg Prod.snd h)
        change ω (i,k) ∈ (if (i,k) = (i,j) then sharpSparseHit else sharpSparseMiss) at Hmiss
        simp only [if_neg Hne] at Hmiss
        exact sharp_sparse_miss_zero Hmiss
      · simp
    rw [hsingle,sharp_sparse_hit_abs Hhit]
  have H := integral_mono (sharp_integrable_finite μ (fun ω => ∑ i, g i ω))
    (sharp_integrable_finite μ (fun ω => f ω)) hpoint
  rw [integral_finsetSum _ (fun i _ => sharp_integrable_finite μ (g i))] at H
  have Hg (i : Fin n) : (∫ ω, g i ω ∂μ) = ((n:ℝ)*ρ*(1-ρ)^(n-1))*c := by
    change (∫ ω, (E i).indicator (fun _ => c) ω ∂μ) = _
    rw [integral_indicator_const c MeasurableSet.of_discrete,smul_eq_mul]
    dsimp [μ,E]
    rw [sharp_sparse_exactly_one_real,hS]
  simp_rw [Hg] at H
  simpa [c,nsmul_eq_mul,mul_assoc] using H


def SharpUniformCorner (u C : ℝ) : Prop :=
  ∀ (n : ℕ) (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (A : Fin n → Fin n → ℝ) (Z : Fin n → Fin n → Ω → ℝ),
    (∀ i j, Measurable (Z i j)) →
    iIndepFun (fun ij : Fin n × Fin n => Z ij.1 ij.2) μ →
    (∀ i j, Integrable (fun ω => |Z i j ω|^u) μ) →
    (∀ i j, (∫ ω, |Z i j ω|^u ∂μ) = 1) →
    (∀ i j, (∫ ω, Z i j ω ∂μ) = 0) →
    (∫ ω, matrixCubeOperator (fun i j => A i j * Z i j ω) ∂μ) ≤
      C*(matrixDualOne 1 (fun j i => A i j) + matrixDualOne 1 A)

theorem theoremA_sharp_corner {u C : ℝ} (hu : 0 < u) (hC : 0 ≤ C)
    (H : SharpUniformCorner u C) : 2 ≤ u := by
  have Hpow : 1+1/u ≤ (1:ℝ)+1/2 := by
    apply sharp_power_bound_exponent (show 0 ≤ 8*C by positivity)
    intro n hn
    have hn' : 0 < n := by omega
    have hn0 : 0 < (n:ℝ) := by exact_mod_cast hn'
    let μ := sharpSparseProduct (Fin n × Fin n) (sharpρ n) (sharpρ_nonneg n) (sharpρ_le_one hn')
    let Z : Fin n → Fin n → ((Fin n × Fin n) → Fin 3) → ℝ := fun i j ω =>
      sharpSparseValue (sharpAmplitude n u) (ω (i,j))
    have Hup := H n _ μ (sharpDense n) Z (fun i j => Measurable.of_discrete)
      (sharpSparseProduct_indep _ _ _) (fun i j => sharp_integrable_finite _ _)
      (fun i j => by
        dsimp [Z,μ]
        rw [sharpSparseProduct_integral_eval _ _ _ (i,j) (fun x => |sharpSparseValue (sharpAmplitude n u) x|^u)]
        exact sharp_sparse_normalized_integral hn' hu)
      (fun i j => by
        dsimp [Z,μ]
        rw [sharpSparseProduct_integral_eval _ _ _ (i,j) (sharpSparseValue (sharpAmplitude n u))]
        exact sharpSparse_integral _ _)
    have Hlo := sharp_sparse_cube_lower (n := n) (a := sharpAmplitude n u) (sharpρ_nonneg n) (sharpρ_le_one hn')
    rw [abs_of_nonneg (sharpAmplitude_nonneg n u)] at Hlo
    change _ ≤ ∫ ω, matrixCubeOperator (fun i j => Z i j ω) ∂μ at Hlo
    have hd : matrixDualOne 1 (sharpDense n) = (n:ℝ)^(1+1/2:ℝ) := by
      rw [sharp_dense_one (by norm_num : (0:ℝ)<1)]
      norm_num
    change _ ≤ C*(matrixDualOne 1 (sharpDense n) + matrixDualOne 1 (sharpDense n)) at Hup
    simp only [sharpDense,one_mul] at Hup
    rw [hd] at Hup
    have Hb := Hlo.trans Hup
    have Hprob := sharp_exactly_one_bound hn'
    change (1:ℝ)/4 ≤ (n:ℝ)*(sharpρ n)*(1-sharpρ n)^(n-1) at Hprob
    have hsmall := mul_le_mul_of_nonneg_left Hprob hn0.le
    have hsmall' := mul_le_mul_of_nonneg_right hsmall (sharpAmplitude_nonneg n u)
    have hsmall'' := mul_le_mul_of_nonneg_left (sharpAmplitude_ge (n := n) hu)
      (by positivity : 0 ≤ (n:ℝ)*(1/4))
    have Hall := hsmall''.trans (hsmall'.trans Hb)
    have hL : (n:ℝ)*(1/4)*(n:ℝ)^(1/u) = (1/4)*(n:ℝ)^(1+1/u) := by
      have HA := Real.rpow_add hn0 1 (1/u)
      rw [Real.rpow_one] at HA
      rw [HA]
      ring
    rw [hL] at Hall
    nlinarith
  have HH : 1/u ≤ (1:ℝ)/2 := by linarith
  linarith [(div_le_iff₀ hu).mp HH]

#print axioms sharp_sparse_cube_lower
#print axioms theoremA_sharp_corner
end
end APSS
