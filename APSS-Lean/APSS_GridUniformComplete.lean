import APSS_GridFinalBound
import APSS_GridUniformNormalization
open MeasureTheory ProbabilityTheory GaussianMeasure
open scoped BigOperators NNReal
namespace APSS
noncomputable section
set_option maxHeartbeats 1500000

def gaussianUniformConstant : ℝ := 4*Real.exp 1*(3+16*gridAbsoluteConstant) + 23040*Real.exp 1

theorem gaussianUniformConstant_nonneg : 0 ≤ gaussianUniformConstant := by
  unfold gaussianUniformConstant gridAbsoluteConstant gridVarianceConstant
  positivity

/-- The normalized Gaussian uniform estimate: no conditional grid hypothesis remains. -/
theorem gaussian_uniform_normalized {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (A : Fin m → Fin n → ℝ) {p q L : ℝ}
    (hp : 1 < p) (hpq : p ≤ q) (hq2 : q < 2)
    (hL : 3/2 ≤ L) (hsize : (m:ℝ)+(n:ℝ) ≤ Real.exp L)
    (hrows : ∀ i, ∑ j, |A i j|^(p/(p-1)) ≤ 1)
    (hcols : ∀ j, ∑ i, |A i j|^q ≤ 1)
    (hweak : ∀ j, (∑ i, |A i j|^(2*q/(2-q)))^(1/(2*q/(2-q))) ≤ Real.sqrt (1/L))
    (hD1 : ∀ x : Fin n → ℝ, (∑ j, |x j|^p ≤ 1) → ∑ i, (rowSquare A x i)^q ≤ 1)
    (hD2 : ∀ y : Fin m → ℝ, (∑ i, |y i|^(q/(q-1)) ≤ 1) →
      ∑ j, (rowSquare (fun j i => A i j) y j)^(p/(p-1)) ≤ 1) :
    Integrable (fun w => matrixOperator p q (gaussianMatrix A w)) (stdGaussianE (m*n)) ∧
      (∫ w, matrixOperator p q (gaussianMatrix A w) ∂stdGaussianE (m*n)) ≤
        gaussianUniformConstant * (p/(p-1))^(1/2+1/q)/(1-q/2) := by
  have hgrid := fun (B : Fin m → Fin n → ℝ) henergy hrow htrans =>
    gaussian_grid_residual_bound hm hn B hp hpq hq2 hL hsize henergy hrow htrans
  obtain ⟨hi,he⟩ := gaussian_uniform_normalized_reduction (K := 4*Real.exp 1*(3+16*gridAbsoluteConstant))
    hm hn A hp hpq hq2 hL hsize hrows hcols hweak hD1 hD2 hgrid
  refine ⟨hi,he.trans ?_⟩
  let t := p/(p-1)
  let θ := 1-q/2
  have hpt : p.HolderConjugate t := (Real.holderConjugate_iff_eq_conjExponent hp).2 rfl
  have hqv : q.HolderConjugate (q/(q-1)) := (Real.holderConjugate_iff_eq_conjExponent (hp.trans_le hpq)).2 rfl
  have ht := (mass_conjugate_parameters hpt hqv hpq hq2).2.2.2.2
  have hθ : 0 < θ := by dsimp [θ]; linarith
  have hθ1 : θ ≤ 1 := by dsimp [θ]; linarith
  have hs : Real.sqrt t ≤ t^(1/2+1/q)/θ := by
    rw [Real.sqrt_eq_rpow]
    calc
      _ ≤ t^(1/2+1/q) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by have := hqv.left_pos; linarith [show 0 ≤ 1/q by positivity])
      _ ≤ _ := (le_div_iff₀ hθ).mpr (mul_le_of_le_one_right (by positivity) hθ1)
  have hC : 0 ≤ 4*Real.exp 1*(3+16*gridAbsoluteConstant) := by unfold gridAbsoluteConstant gridVarianceConstant; positivity
  change 4*Real.exp 1*(3+16*gridAbsoluteConstant)*Real.sqrt t + 23040*Real.exp 1*t^(1/2+1/q)/θ ≤
    gaussianUniformConstant*t^(1/2+1/q)/θ
  unfold gaussianUniformConstant
  have H := mul_le_mul_of_nonneg_left hs hC
  calc
    _ ≤ 4*Real.exp 1*(3+16*gridAbsoluteConstant)*(t^(1/2+1/q)/θ) +
        23040*Real.exp 1*t^(1/2+1/q)/θ := add_le_add H le_rfl
    _ = _ := by ring

/-- Uniform estimate for arbitrary matrices, including the zero matrix. -/
theorem gaussian_uniform_bound {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (A : Fin m → Fin n → ℝ) {p q L : ℝ}
    (hp : 1 < p) (hpq : p ≤ q) (hq2 : q < 2)
    (hL : 3/2 ≤ L) (hsize : (m:ℝ)+(n:ℝ) ≤ Real.exp L) :
    Integrable (fun w => matrixOperator p q (gaussianMatrix A w)) (stdGaussianE (m*n)) ∧
      (∫ w, matrixOperator p q (gaussianMatrix A w) ∂stdGaussianE (m*n)) ≤
        gaussianUniformConstant * (p/(p-1))^(1/2+1/q)/(1-q/2) * gridUniformScale p q L A := by
  apply gaussian_uniform_homogeneous_reduction A hn hp hpq hq2 (by linarith)
  intro B hB
  obtain ⟨hrows,hcols,hweak,hD1,hD2⟩ := hB
  exact gaussian_uniform_normalized hm hn B hp hpq hq2 hL hsize hrows hcols hweak hD1 hD2

/-- The dimension-dependent logarithm of the manuscript meets the hypotheses. -/
theorem gaussian_uniform_log_parameters {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    let L := Real.log (2*Real.exp 1*(m:ℝ)*(n:ℝ))
    3/2 ≤ L ∧ (m:ℝ)+(n:ℝ) ≤ Real.exp L := by
  intro L
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hD : 0 < 2*Real.exp 1*(m:ℝ)*(n:ℝ) := by positivity
  have hE : 1 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1:ℝ)]
  have hprod : (m:ℝ)+(n:ℝ) ≤ 2*(m:ℝ)*(n:ℝ) := by
    nlinarith [mul_le_mul_of_nonneg_left hn1 (show 0 ≤ (m:ℝ) by positivity),
      mul_le_mul_of_nonneg_left hm1 (show 0 ≤ (n:ℝ) by positivity)]
  have hDge : 2*Real.exp 1 ≤ 2*Real.exp 1*(m:ℝ)*(n:ℝ) := by
    nlinarith [mul_le_mul_of_nonneg_left hm1 (show 0 ≤ 2*Real.exp 1 by positivity),
      mul_le_mul_of_nonneg_right hn1 (show 0 ≤ 2*Real.exp 1*(m:ℝ) by positivity)]
  refine ⟨?_,?_⟩
  · have H := Real.log_le_log (show 0 < 2*Real.exp 1 by positivity) hDge
    rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne',Real.log_exp] at H
    change _ ≤ Real.log (2*Real.exp 1*(m:ℝ)*(n:ℝ))
    linarith [Real.log_two_gt_d9]
  · dsimp [L]
    rw [Real.exp_log hD]
    calc
      _ ≤ 2*(m:ℝ)*(n:ℝ) := hprod
      _ ≤ _ := by
        nlinarith [mul_le_mul_of_nonneg_left hE (show 0 ≤ 2*(m:ℝ)*(n:ℝ) by positivity)]

/-- Exact uniform lemma of the manuscript (on standard Gaussian coordinates). -/
theorem gaussian_uniform_manuscript {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (A : Fin m → Fin n → ℝ) {p q : ℝ}
    (hp : 1 < p) (hpq : p ≤ q) (hq2 : q < 2) :
    let L := Real.log (2*Real.exp 1*(m:ℝ)*(n:ℝ))
    Integrable (fun w => matrixOperator p q (gaussianMatrix A w)) (stdGaussianE (m*n)) ∧
      (∫ w, matrixOperator p q (gaussianMatrix A w) ∂stdGaussianE (m*n)) ≤
        gaussianUniformConstant * (p/(p-1))^(1/2+1/q)/(1-q/2) * gridUniformScale p q L A :=
  gaussian_uniform_bound hm hn A hp hpq hq2 (gaussian_uniform_log_parameters hm hn).1
    (gaussian_uniform_log_parameters hm hn).2

#print axioms gaussianUniformConstant_nonneg
#print axioms gaussian_uniform_bound
#print axioms gaussian_uniform_log_parameters
#print axioms gaussian_uniform_manuscript
#print axioms gaussian_uniform_normalized
end
end APSS
