import APSS_RankedNormalized
import Mathlib.Data.Real.Pointwise
open MeasureTheory ProbabilityTheory GaussianMeasure Set
open scoped BigOperators Pointwise
namespace APSS
noncomputable section
set_option maxHeartbeats 1500000

theorem ranked_gridMagnitude_scale {n : ℕ} (b : Fin n → ℝ) {c : ℝ}
    (hc : 0 ≤ c) (j : Fin n) :
    gridMagnitude (fun k => c*b k) j.val = c*gridMagnitude b j.val := by
  let f : Fin n → ℝ := fun k => -|c*b k|
  have hm : Monotone (f ∘ gridSort b) := by
    intro k l hkl
    change -|c*b (gridSort b k)| ≤ -|c*b (gridSort b l)|
    simp only [abs_mul,abs_of_nonneg hc]
    have H := Tuple.monotone_sort (fun k => -|b k|) hkl
    change -|b (gridSort b k)| ≤ -|b (gridSort b l)| at H
    exact neg_le_neg (mul_le_mul_of_nonneg_left (neg_le_neg_iff.mp H) hc)
  have H := (Tuple.unique_monotone (Tuple.monotone_sort f) hm)
  have E := congrFun H j
  change -|c*b (gridSort (fun k => c*b k) j)| = -|c*b (gridSort b j)| at E
  simp only [gridMagnitude,dif_pos j.isLt]
  rw [neg_inj.mp E,abs_mul,abs_of_nonneg hc]

theorem weakRankValue_scale {n : ℕ} (b : Fin n → ℝ) {c : ℝ} (hc : 0 ≤ c) :
    weakRankValue (fun j => c*b j) = c*weakRankValue b := by
  unfold weakRankValue
  have H (j : Fin n) : gridMagnitude (fun k => c*b k) j.val * Real.sqrt (Real.log ((j.val:ℝ)+2)) =
      c*(gridMagnitude b j.val*Real.sqrt (Real.log ((j.val:ℝ)+2))) := by
    rw [ranked_gridMagnitude_scale b hc j,mul_assoc]
  simp_rw [H]
  have hset : (Set.range fun j : Fin n => c*(gridMagnitude b j.val*Real.sqrt (Real.log ((j.val:ℝ)+2)))) =
      c • (Set.range fun j : Fin n => gridMagnitude b j.val*Real.sqrt (Real.log ((j.val:ℝ)+2))) := by
    ext r
    simp only [Set.mem_range,Set.mem_smul_set]
    constructor
    · rintro ⟨j,rfl⟩
      exact ⟨_,⟨j,rfl⟩,rfl⟩
    · rintro ⟨_,⟨j,rfl⟩,rfl⟩
      exact ⟨j,rfl⟩
  rw [hset,Real.sSup_smul_of_nonneg hc]
  rfl

theorem weakRankValue_nonneg {n : ℕ} (b : Fin n → ℝ) : 0 ≤ weakRankValue b := by
  by_cases hn : n = 0
  · subst n
    unfold weakRankValue
    simp
  · let j : Fin n := ⟨0,Nat.pos_of_ne_zero hn⟩
    exact (mul_nonneg (gridMagnitude_nonneg b _) (Real.sqrt_nonneg _)).trans (weakRankValue_test b j)

def rankedColumnNorm {m n : ℕ} (s : ℝ) (A : Fin m → Fin n → ℝ) : ℝ :=
   weakRankValue (fun j => (∑ i, |A i j|^s)^(1/s))

theorem rankedColumnNorm_scale {m n : ℕ} (A : Fin m → Fin n → ℝ)
    {s c : ℝ} (hs : 0 < s) (hc : 0 ≤ c) :
    rankedColumnNorm s (fun i j => c*A i j) = c*rankedColumnNorm s A := by
  unfold rankedColumnNorm
  have H (j : Fin n) :
      (∑ i, |c*A i j|^s)^(1/s) = c*(∑ i, |A i j|^s)^(1/s) := by
    simp_rw [abs_mul,abs_of_nonneg hc,Real.mul_rpow hc (abs_nonneg _),←Finset.mul_sum]
    rw [Real.mul_rpow (Real.rpow_nonneg hc _) (by positivity),←Real.rpow_mul hc,mul_one_div_cancel hs.ne',Real.rpow_one]
  simp_rw [H]
  exact weakRankValue_scale _ hc

def rankedGaussianScale {m n : ℕ} (p q : ℝ) (A : Fin m → Fin n → ℝ) : ℝ :=
  gridSquareFunctionSup p q A + gridSquareFunctionSup (q/(q-1)) (p/(p-1)) (fun j i => A i j) +
    rankedColumnNorm (2*q/(2-q)) A

theorem rankedGaussianScale_nonneg {m n : ℕ} (A : Fin m → Fin n → ℝ)
    {p q : ℝ} (hp : 1 < p) (hq : 1 < q) :
    0 ≤ rankedGaussianScale p q A := by
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  have ht : 0 < p/(p-1) := by positivity
  have hv : 0 < q/(q-1) := by positivity
  unfold rankedGaussianScale rankedColumnNorm
  exact add_nonneg (add_nonneg (gridSquareFunctionSup_nonneg A hp0 hq0)
    (gridSquareFunctionSup_nonneg _ hv ht)) (weakRankValue_nonneg _)

/-- Full homogeneous upper estimate for the subquadratic region of Theorem B.
The epsilon normalization also covers the zero matrix without division by zero. -/
theorem rankedGaussian_homogeneous {m n : ℕ} (hd : 0 < m*n)
    (A : Fin m → Fin n → ℝ) {p q : ℝ} (hp : 1 < p) (hpq : p ≤ q) (hq2 : q < 2) :
    (∫ z, matrixOperator p q (gaussianMatrix A z) ∂stdGaussianE (m*n)) ≤
      (rankedGaussianC*((p/(p-1))^(1/2+1/q)/(1-q/2)))*rankedGaussianScale p q A := by
  let S := rankedGaussianScale p q A
  let C := rankedGaussianC*((p/(p-1))^(1/2+1/q)/(1-q/2))
  let X := ∫ z, matrixOperator p q (gaussianMatrix A z) ∂stdGaussianE (m*n)
  have hq : 1 < q := hp.trans_le hpq
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  have ht : 0 < p/(p-1) := by positivity
  have hv : 0 < q/(q-1) := by positivity
  have hs : 0 < 2*q/(2-q) := by positivity
  have hd1 := gridSquareFunctionSup_nonneg A hp0 hq0
  have hd2 := gridSquareFunctionSup_nonneg (fun j i => A i j) hv ht
  have hl : 0 ≤ rankedColumnNorm (2*q/(2-q)) A := weakRankValue_nonneg _
  have hS : 0 ≤ S := rankedGaussianScale_nonneg A hp hq
  have H (ε : ℝ) (he : 0 < ε) : X ≤ C*(S+ε) := by
    let a := S+ε
    have ha : 0 < a := add_pos_of_nonneg_of_pos hS he
    let B : Fin m → Fin n → ℝ := fun i j => a⁻¹*A i j
    have hc : 0 ≤ a⁻¹ := by positivity
    have h1 : gridSquareFunctionSup p q B ≤ 1 := by
      rw [gridSquareFunctionSup_scale A hq0 hc,←div_eq_inv_mul]
      apply (div_le_iff₀ ha).2
      dsimp [a,S,rankedGaussianScale]
      linarith
    have h2 : gridSquareFunctionSup (q/(q-1)) (p/(p-1)) (fun j i => B i j) ≤ 1 := by
      rw [gridSquareFunctionSup_scale (fun j i => A i j) ht hc,←div_eq_inv_mul]
      apply (div_le_iff₀ ha).2
      dsimp [a,S,rankedGaussianScale]
      linarith
    have h3 : rankedColumnNorm (2*q/(2-q)) B ≤ 1 := by
      rw [rankedColumnNorm_scale A hs hc,←div_eq_inv_mul]
      apply (div_le_iff₀ ha).2
      dsimp [a,S,rankedGaussianScale]
      linarith
    have hB := rankedGaussian_normalized hd B hp hpq hq2 h1 h2 h3
    have E : (fun z => matrixOperator p q (gaussianMatrix A z)) =
      fun z => a*matrixOperator p q (gaussianMatrix B z) := by
      funext z
      rw [←gridUniform_matrixOperator_scale (gaussianMatrix B z) hp0 hq0 ha.le]
      congr 1
      funext i j
      unfold gaussianMatrix B
      rw [←mul_assoc,←mul_assoc,mul_inv_cancel₀ ha.ne',one_mul]
    change X ≤ C*a
    unfold X
    rw [E,integral_const_mul,mul_comm C a]
    exact mul_le_mul_of_nonneg_left hB ha.le
  change X ≤ C*S
  apply le_of_forall_pos_le_add
  intro ε he
  have hδ : 0 < ε/(|C|+1) := div_pos he (by positivity)
  have HH := H (ε/(|C|+1)) hδ
  have hc : C*(ε/(|C|+1)) ≤ ε := by
    rw [←mul_div_assoc]
    apply (div_le_iff₀ (by positivity : 0 < |C|+1)).2
    nlinarith [le_abs_self C]
  rw [mul_add] at HH
  linarith

#print axioms ranked_gridMagnitude_scale
#print axioms weakRankValue_scale
#print axioms weakRankValue_nonneg
#print axioms rankedColumnNorm_scale
#print axioms rankedGaussianScale_nonneg
#print axioms rankedGaussian_homogeneous
end
end APSS
