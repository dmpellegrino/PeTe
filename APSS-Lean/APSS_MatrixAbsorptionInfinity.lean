module
public import APSS_MatrixAbsorptionQOne
public import Mathlib.Topology.Algebra.Order.Field
public section
open Set MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal Topology
namespace APSS
set_option maxHeartbeats 1000000

abbrev MatrixCube (n : ℕ) := {x : Fin n → ℝ // ∀ j, |x j| ≤ 1}

def matrixCubeZero (n : ℕ) : MatrixCube n := ⟨0, by simp⟩

theorem matrixCube_compact (n : ℕ) :
    IsCompact {x : Fin n → ℝ | ∀ j, |x j| ≤ 1} := by
  have he : {x : Fin n → ℝ | ∀ j, |x j| ≤ 1} = Icc (-1 : Fin n → ℝ) 1 := by
    ext x
    constructor
    · intro hx
      exact ⟨fun j => (abs_le.mp (hx j)).1, fun j => (abs_le.mp (hx j)).2⟩
    · intro hx j
      exact abs_le.mpr ⟨hx.1 j, hx.2 j⟩
  rw [he]
  exact isCompact_Icc

/-- The actual operator norm from the finite cube to the sum norm. -/
@[expose] noncomputable def matrixCubeOperator {m n : ℕ}
    (V : Fin m → Fin n → ℝ) : ℝ :=
  sSup (Set.range fun x : MatrixCube n => matrixTotalTest 1 V x.val)

theorem matrixCubeOperator_continuous {m n : ℕ} :
    Continuous (matrixCubeOperator (m := m) (n := n)) := by
  letI : CompactSpace (MatrixCube n) := isCompact_iff_compactSpace.mp (matrixCube_compact n)
  unfold matrixCubeOperator
  refine matrix_continuous_testSup (fun (V : Fin m → Fin n → ℝ) (x : MatrixCube n) =>
    matrixTotalTest 1 V x.val) ?_
  change Continuous (fun z : (Fin m → Fin n → ℝ) × MatrixCube n =>
    matrixTotalTest 1 z.1 z.2.val)
  have H : Continuous (fun z : (Fin m → Fin n → ℝ) × MatrixCube n =>
      (z.1,z.2.val)) := continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  have HH := (matrixTotalTest_continuous (m := m) (n := n) (q := 1) (by norm_num)).comp H
  simpa only [Function.comp_def] using HH

theorem matrixCubeOperator_bdd {m n : ℕ} (V : Fin m → Fin n → ℝ) :
    BddAbove (Set.range fun x : MatrixCube n => matrixTotalTest 1 V x.val) := by
  letI : CompactSpace (MatrixCube n) := isCompact_iff_compactSpace.mp (matrixCube_compact n)
  refine matrix_testSup_bdd (fun x : MatrixCube n => matrixTotalTest 1 V x.val) ?_
  have H : Continuous (fun x : MatrixCube n => (V,x.val)) :=
    continuous_const.prodMk continuous_subtype_val
  have HH := (matrixTotalTest_continuous (m := m) (n := n) (q := 1) (by norm_num)).comp H
  simpa only [Function.comp_def] using HH

theorem matrixCubeOperator_nonneg {m n : ℕ} (V : Fin m → Fin n → ℝ) :
    0 ≤ matrixCubeOperator V :=
  (matrixTotalTest_nonneg 1 V _).trans
    (le_csSup (matrixCubeOperator_bdd V) (Set.mem_range_self (matrixCubeZero n)))

theorem matrixCubeOperator_le_entrySum {m n : ℕ} (V : Fin m → Fin n → ℝ) :
    matrixCubeOperator V ≤ ∑ i, ∑ j, |V i j| := by
  letI : Nonempty (MatrixCube n) := ⟨matrixCubeZero n⟩
  unfold matrixCubeOperator
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨x,rfl⟩
  unfold matrixTotalTest matrixRowPower
  simp only [Real.rpow_one]
  apply Finset.sum_le_sum
  intro i _
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (x.property j)

theorem matrixCubeOperator_measurable {Ω : Type*} [MeasurableSpace Ω] {m n : ℕ}
    (X : Fin m → Fin n → Ω → ℝ) (hX : ∀ i j, Measurable (X i j)) :
    Measurable (fun ω => matrixCubeOperator (fun i j => X i j ω)) :=
  matrixCubeOperator_continuous.measurable.comp (measurable_random_matrix X hX)

theorem matrixCubeOperator_memLp {Ω : Type*} [MeasurableSpace Ω] {m n : ℕ} {r : ℝ}
    (hr : 0 < r) (μ : Measure Ω) (X : Fin m → Fin n → Ω → ℝ)
    (hX : ∀ i j, Measurable (X i j)) (hi : ∀ i j, Integrable (fun ω => |X i j ω|^r) μ) :
    MemLp (fun ω => matrixCubeOperator (fun i j => X i j ω)) (ENNReal.ofReal r) μ :=
  (matrix_entrySum_memLp μ X r hr hX hi).mono'
    (matrixCubeOperator_measurable X hX).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_of_nonneg (matrixCubeOperator_nonneg _)]
      exact matrixCubeOperator_le_entrySum _)

/-- The cube dual supremum is attained by the vector of ones. -/
theorem matrixDualOne_eq_cubeSup {m n : ℕ} {s : ℝ} (hs : 0 < s)
    (V : Fin m → Fin n → ℝ) :
    matrixDualOne s V = sSup (Set.range fun b : MatrixCube m => matrixDualTest s V b.val) := by
  let b : MatrixCube m := ⟨fun _ => 1, by simp⟩
  have hb : BddAbove (Set.range fun b : MatrixCube m => matrixDualTest s V b.val) := by
    refine ⟨matrixDualOne s V, ?_⟩
    rintro _ ⟨x,rfl⟩
    exact matrixDualTest_le_dualOne hs V x.val x.property
  apply le_antisymm
  · exact le_csSup hb (Set.mem_range_self b)
  · exact csSup_le ⟨_, Set.mem_range_self b⟩ (by
      rintro _ ⟨x,rfl⟩
      exact matrixDualTest_le_dualOne hs V x.val x.property)

theorem matrixCubeOperator_le_finite {m n : ℕ} {p : ℝ} (hp : 0 < p)
    (V : Fin m → Fin n → ℝ) :
    matrixCubeOperator V ≤ ((n : ℝ)+1)^(1/p) * matrixOperator p 1 V := by
  letI : Nonempty (MatrixCube n) := ⟨matrixCubeZero n⟩
  unfold matrixCubeOperator
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨x,rfl⟩
  have H := matrixOperator_global hp (q := 1) (by norm_num) V x.val
  simp only [Real.rpow_one] at H
  have hs : (∑ j, |x.val j|^p) ≤ (n : ℝ)+1 := by
    calc
      _ ≤ ∑ _j : Fin n, (1:ℝ) := Finset.sum_le_sum fun j _ => by
        simpa only [Real.one_rpow] using Real.rpow_le_rpow (abs_nonneg _) (x.property j) hp.le
      _ ≤ _ := by simp
  change (∑ i, |∑ j, V i j*x.val j|^(1:ℝ)) ≤ _
  rw [mul_comm]
  simp only [Real.rpow_one]
  exact H.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity) hs (by positivity))
    (matrixOperator_nonneg hp (by norm_num) V))

theorem matrixDOne_le_cube {m n : ℕ} {p : ℝ} (hp : 0 < p) (A : Fin m → Fin n → ℝ) :
    matrixDOne p 1 A ≤ matrixDualOne 1 (fun j i => A i j) := by
  letI : Nonempty (MatrixTestBall n p) := ⟨matrixTestZero n p hp⟩
  unfold matrixDOne matrixDualSup
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨b,rfl⟩
  exact matrixDualTest_le_dualOne (by norm_num) _ _ (matrixTest_abs_le_one hp b)

theorem matrixDualOne_le_one {m n : ℕ} {s : ℝ} (hs : 1 ≤ s) (V : Fin m → Fin n → ℝ) :
    matrixDualOne s V ≤ matrixDualOne 1 V := by
  let a : Fin n → ℝ := fun j => (∑ i, (V i j)^2)^(1/2:ℝ)
  have ha (j : Fin n) : 0 ≤ a j := by dsimp [a]; positivity
  have he (j : Fin n) : (∑ i, ((1:ℝ)*V i j)^2)^(s/2) = (a j)^s := by
    simp only [one_mul,a]
    rw [← Real.rpow_mul (by positivity), show (1/2:ℝ)*s=s/2 by ring]
  unfold matrixDualOne matrixDualTest
  simp only [he]
  have H := Real.rpow_le_rpow (Finset.sum_nonneg fun j _ => Real.rpow_nonneg (ha j) s)
    (matrix_sum_power_le Finset.univ a s hs ha) (show 0 ≤ 1/s by positivity)
  rw [← Real.rpow_mul (Finset.sum_nonneg fun j _ => ha j),
    mul_one_div_cancel (show s ≠ 0 by linarith), Real.rpow_one] at H
  simpa only [one_mul,div_one,Real.rpow_one,a] using H

theorem matrix_absorption_infinity_qone {Ω : Type*} [MeasurableSpace Ω] {m n : ℕ} {h : ℝ}
    (hh : 2 ≤ h) (k : ℕ) (hk : h ≤ k)
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Fin m → Fin n → Ω → ℝ) (A : Fin m → Fin n → ℝ)
    (hX : ∀ i j, Measurable (X i j))
    (hind : iIndepFun (fun ij : Fin m × Fin n => X ij.1 ij.2) μ)
    (hi : ∀ i j, Integrable (fun ω => |X i j ω|^h) μ)
    (hX2 : ∀ i j, MemLp (X i j) 2 μ)
    (hcenter : ∀ i j, (∫ ω, X i j ω ∂μ) = 0)
    (hvar : ∀ i j, (∫ ω, (X i j ω)^2 ∂μ) ≤ (A i j)^2) :
    lpNorm (fun ω => matrixCubeOperator (fun i j => X i j ω)) (ENNReal.ofReal h) μ ≤
      matrixDualOne 1 (fun j i => A i j) +
        2*(2*(k.factorial : ℝ)*Real.exp (1/2))^(1/h) *
          lpNorm (fun ω => matrixDualOne 1 (fun i j => X i j ω)) (ENNReal.ofReal h) μ := by
  have hh0 : 0 < h := by linarith
  let Z : Ω → ℝ := fun ω => matrixCubeOperator (fun i j => X i j ω)
  let D : Ω → ℝ := fun ω => matrixDualOne 1 (fun i j => X i j ω)
  let C : ℝ := (2*(k.factorial : ℝ)*Real.exp (1/2))^(1/h)
  let N : ℝ := (n : ℝ)+1
  let B : ℝ := matrixDualOne 1 (fun j i => A i j)+2*C*lpNorm D (ENNReal.ofReal h) μ
  have hN : 0 < N := by dsimp [N]; positivity
  have hd : MemLp D (ENNReal.ofReal h) μ :=
    memLp_of_nonneg_power_integrable μ D h hh0 (matrixDualOne_measurable (by norm_num) X hX)
      (fun _ => matrixDualTest_nonneg 1 _ _)
      (matrixDualOne_moment_integrable le_rfl hh0 μ X hX hi)
  have hB (p : ℝ) (hp : 2 ≤ p) :
      lpNorm Z (ENNReal.ofReal h) μ ≤ N^(1/p)*B := by
    have hp1 : 1 < p := by linarith
    have hp0 : 0 < p := by linarith
    let s := p/(p-1)
    have hps : p.HolderConjugate s := (Real.holderConjugate_iff_eq_conjExponent hp1).2 rfl
    have hs2 : s ≤ 2 := by
      dsimp [s]
      apply (div_le_iff₀ (by linarith : 0 < p-1)).2
      linarith
    let F : Ω → ℝ := fun ω => matrixOperator p 1 (fun i j => X i j ω)
    let G : Ω → ℝ := fun ω => matrixDualOne s (fun i j => X i j ω)
    have hf : MemLp F (ENNReal.ofReal h) μ :=
      memLp_of_nonneg_power_integrable μ F h hh0
        (matrixOperator_measurable hp0 (by norm_num) X hX)
        (fun _ => matrixOperator_nonneg hp0 (by norm_num) _)
        (matrixOperator_moment_integrable hp0 le_rfl hh0 μ X hX hi)
    have HZ := lpNorm_mono_real (hf.const_smul (N^(1/p))) (f := Z)
      (fun ω => by
        rw [Real.norm_of_nonneg (matrixCubeOperator_nonneg _)]
        exact matrixCubeOperator_le_finite hp0 _)
    rw [lpNorm_const_smul] at HZ
    change lpNorm Z (ENNReal.ofReal h) μ ≤ ‖N^(1/p)‖ * lpNorm F (ENNReal.ofReal h) μ at HZ
    rw [Real.norm_of_nonneg (by positivity)] at HZ
    have HG := lpNorm_mono_real hd (f := G) (fun ω => by
      change ‖matrixDualOne s (fun i j => X i j ω)‖ ≤ matrixDualOne 1 (fun i j => X i j ω)
      rw [Real.norm_of_nonneg (show 0 ≤ matrixDualOne s (fun i j => X i j ω) from matrixDualTest_nonneg s _ _)]
      exact matrixDualOne_le_one hps.symm.lt.le _)
    have HF := matrix_absorption_qone hps (hs2.trans hh) k hk μ X A hX hind hi hX2 hcenter hvar
    change lpNorm F (ENNReal.ofReal h) μ ≤ matrixDOne p 1 A + 2*C*lpNorm G (ENNReal.ofReal h) μ at HF
    calc
      _ ≤ N^(1/p)*lpNorm F (ENNReal.ofReal h) μ := HZ
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (HF.trans (add_le_add (matrixDOne_le_cube hp0 A)
          (mul_le_mul_of_nonneg_left HG (by dsimp [C]; positivity)))) (by positivity)
  have Hlim : Tendsto (fun p : ℝ => N^(1/p)*B) atTop (𝓝 B) := by
    have H : Tendsto (fun p : ℝ => 1/p) atTop (𝓝 0) := by
      simpa only [one_div] using (tendsto_inv_atTop_zero : Tendsto (fun p : ℝ => p⁻¹) atTop (𝓝 0))
    have H' := (Real.continuousAt_const_rpow hN.ne' (b := 0)).tendsto.comp H
    simpa only [Function.comp_def, Real.rpow_zero, one_mul] using H'.mul_const B
  exact ge_of_tendsto Hlim ((eventually_ge_atTop (2:ℝ)).mono hB)

#print axioms matrixCube_compact
#print axioms matrixCubeOperator
#print axioms matrixCubeOperator_continuous
#print axioms matrixCubeOperator_bdd
#print axioms matrixCubeOperator_nonneg
#print axioms matrixCubeOperator_le_entrySum
#print axioms matrixCubeOperator_measurable
#print axioms matrixCubeOperator_memLp
#print axioms matrixDualOne_eq_cubeSup
#print axioms matrixCubeOperator_le_finite
#print axioms matrixDOne_le_cube
#print axioms matrixDualOne_le_one
#print axioms matrix_absorption_infinity_qone
end APSS
