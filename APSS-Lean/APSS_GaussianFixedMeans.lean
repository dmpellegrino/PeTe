import APSS_GaussianWeakVariance
import APSS_WeightedIntegral

open MeasureTheory ProbabilityTheory GaussianMeasure
open scoped BigOperators NNReal
namespace APSS
noncomputable section
set_option maxHeartbeats 1000000

/-- The Euclidean Gaussian measure has the same product law in coordinates. -/
theorem stdGaussianE_coord_map (d : ℕ) :
    (stdGaussianE d).map (fun w : GSpace d => fun i : Fin d => w i) =
      stdGaussianPi d := by
  unfold stdGaussianE
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  have he : (fun w : GSpace d => fun i : Fin d => w i) ∘
      (EuclideanSpace.equiv (Fin d) ℝ).symm = id := by
    funext w i
    rfl
  rw [he,Measure.map_id]

theorem stdGaussianE_coord_law (d : ℕ) (i : Fin d) :
    (stdGaussianE d).map (fun w : GSpace d => w i) = gaussianReal 0 1 := by
  rw [← map_eval_stdGaussianPi i,← stdGaussianE_coord_map d,
    Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

theorem stdGaussianE_coord_independent (d : ℕ) :
    iIndepFun (fun (i : Fin d) (w : GSpace d) => w i) (stdGaussianE d) := by
  apply (iIndepFun_iff_map_fun_eq_pi_map (fun i => by fun_prop)).2
  rw [stdGaussianE_coord_map]
  simp_rw [stdGaussianE_coord_law]
  rfl

/-- First moment of a fixed-vector Gaussian output, derived from the exact
row moment and integral Jensen, on the Euclidean Gaussian space. The indexing
injection also permits transposed outputs on precisely the same space. -/
theorem gaussian_fixed_output_mean {d m n : ℕ} (A : Fin m → Fin n → ℝ)
    (x : Fin n → ℝ) (e : Fin m × Fin n → Fin d) (he : Function.Injective e)
    {q : ℝ} (hq : 1 ≤ q) :
    let F := fun w : GSpace d => (∑ i, |∑ j, A i j*x j*w (e (i,j))|^q)^(1/q)
    Integrable F (stdGaussianE d) ∧
      (∫ w, F w ∂stdGaussianE d) ≤
        (∑ i, (rowSquare A x i)^q)^(1/q) *
        (∫ a, |a|^q ∂gaussianReal 0 1)^(1/q) := by
  intro F
  let μ := stdGaussianE d
  let g := fun (i : Fin m) (j : Fin n) (w : GSpace d) => w (e (i,j))
  let P := fun w => ∑ i, |∑ j, A i j*x j*g i j w|^q
  have hq0 : 0 < q := by linarith
  have hg (i : Fin m) (j : Fin n) : μ.map (g i j) = gaussianReal 0 1 :=
    stdGaussianE_coord_law d (e (i,j))
  have hind (i : Fin m) : iIndepFun (g i) μ :=
    (stdGaussianE_coord_independent d).precomp
      (show Function.Injective (fun j : Fin n => e (i,j)) from
        fun a b h => congrArg Prod.snd (he h))
  have hPi : Integrable P μ := integrable_finsetSum _ fun i _ =>
    gaussian_weighted_power_integrable (hind i) (hg i) (fun j => A i j*x j) hq0.le
  have hP0 (w : GSpace d) : 0 ≤ P w := by dsimp [P]; positivity
  have hF0 (w : GSpace d) : 0 ≤ F w := by dsimp [F]; positivity
  have hFmeas : Measurable F := by
    dsimp [F]
    fun_prop
  have hdom (w : GSpace d) : F w ≤ 1+P w := by
    change P w^(1/q) ≤ 1+P w
    by_cases h : P w ≤ 1
    · have H := Real.rpow_le_rpow (hP0 w) h (by positivity : 0 ≤ 1/q)
      rw [Real.one_rpow] at H
      linarith [hP0 w]
    · have hqinv : 1/q ≤ (1:ℝ) := (div_le_iff₀ hq0).mpr (by simpa using hq)
      have H := Real.rpow_le_rpow_of_exponent_le (le_of_not_ge h) hqinv
      rw [Real.rpow_one] at H
      linarith
  have hFi : Integrable F μ :=
    ((integrable_const (1:ℝ)).add hPi).mono' hFmeas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun w => by rw [Real.norm_of_nonneg (hF0 w)]; exact hdom w)
  have hpow (w : GSpace d) : (F w)^q = P w := by
    change (P w^(1/q))^q = P w
    rw [← Real.rpow_mul (hP0 w),one_div_mul_cancel hq0.ne',Real.rpow_one]
  have hFq : Integrable (fun w => (F w)^q) μ := hPi.congr (Filter.Eventually.of_forall fun w => (hpow w).symm)
  have H := first_le_power_moment μ F q hq (Filter.Eventually.of_forall hF0) hFi hFq
  simp_rw [hpow] at H
  have hP := expected_row_power_sum A x hind hg q hq0.le
  change (∫ w, P w ∂μ) = _ at hP
  rw [hP,Real.mul_rpow (by dsimp [rowSquare]; positivity)
    (integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _)] at H
  exact ⟨hFi,H⟩

/-- Gaussian moment factor with exactly the exponent used by the manuscript. -/
def gaussianMomentFactor (q : ℝ) : ℝ :=
  (∫ a, |a|^q ∂gaussianReal 0 1)^(1/q)

theorem gaussianMomentFactor_nonneg (q : ℝ) : 0 ≤ gaussianMomentFactor q := by
  unfold gaussianMomentFactor
  positivity

/-- Column-side fixed-vector mean in the exact matrix representation. -/
theorem gaussian_column_mean {m n : ℕ} (B : Fin m → Fin n → ℝ) (x : Fin n → ℝ)
    {q : ℝ} (hq : 1 ≤ q) (hD : ∑ i, (rowSquare B x i)^q ≤ 1) :
    let F := fun w => (∑ i, |∑ j, gaussianMatrix B w i j*x j|^q)^(1/q)
    Integrable F (stdGaussianE (m*n)) ∧
      (∫ w, F w ∂stdGaussianE (m*n)) ≤ gaussianMomentFactor q := by
  intro F
  obtain ⟨hi,he⟩ := gaussian_fixed_output_mean B x finProdFinEquiv finProdFinEquiv.injective hq
  have hh : (fun w : GSpace (m*n) => (∑ i, |∑ j, B i j*x j*w (finProdFinEquiv (i,j))|^q)^(1/q)) = F := by
    funext w
    dsimp [F,gaussianMatrix]
    simp_rw [mul_right_comm (B _ _) (x _) (w _)]
  rw [hh] at hi he
  refine ⟨hi,he.trans ?_⟩
  have H : (∑ i, (rowSquare B x i)^q)^(1/q) ≤ 1 := by
    simpa only [Real.one_rpow] using Real.rpow_le_rpow
      (by dsimp [rowSquare]; positivity : 0 ≤ ∑ i, (rowSquare B x i)^q)
      hD (by positivity : 0 ≤ 1/q)
  exact mul_le_of_le_one_left (gaussianMomentFactor_nonneg q) H

/-- Row-side fixed-vector mean on the same Gaussian coordinates. -/
theorem gaussian_row_mean {m n : ℕ} (B : Fin m → Fin n → ℝ) (y : Fin m → ℝ)
    {t : ℝ} (ht : 1 ≤ t) (hD : ∑ j, (rowSquare (fun j i => B i j) y j)^t ≤ 1) :
    let F := fun w => (∑ j, |∑ i, gaussianMatrix B w i j*y i|^t)^(1/t)
    Integrable F (stdGaussianE (m*n)) ∧
      (∫ w, F w ∂stdGaussianE (m*n)) ≤ gaussianMomentFactor t := by
  intro F
  let e : Fin n × Fin m → Fin (m*n) := fun ji => finProdFinEquiv (ji.2,ji.1)
  have he : Function.Injective e := by
    intro a b h
    have h' := finProdFinEquiv.injective h
    exact Prod.ext (congrArg Prod.snd h') (congrArg Prod.fst h')
  obtain ⟨hi,hmean⟩ := gaussian_fixed_output_mean (fun j i => B i j) y e he ht
  have hh : (fun w : GSpace (m*n) => (∑ j, |∑ i, B i j*y i*w (e (j,i))|^t)^(1/t)) = F := by
    funext w
    dsimp [F,gaussianMatrix,e]
    simp_rw [mul_right_comm (B _ _) (y _) (w _)]
  rw [hh] at hi hmean
  refine ⟨hi,hmean.trans ?_⟩
  have H : (∑ j, (rowSquare (fun j i => B i j) y j)^t)^(1/t) ≤ 1 := by
    simpa only [Real.one_rpow] using Real.rpow_le_rpow
      (by dsimp [rowSquare]; positivity : 0 ≤ ∑ j, (rowSquare (fun j i => B i j) y j)^t)
      hD (by positivity : 0 ≤ 1/t)
  exact mul_le_of_le_one_left (gaussianMomentFactor_nonneg t) H

/-- The normalized dyadic-band estimate with no probabilistic hypotheses:
the row/column square-function, entry band, and column weak-variance
normalizations are deterministic. -/
theorem gaussian_band_normalized {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (B : Fin m → Fin n → ℝ)
    {p q u L C : ℝ} (hp : 1 < p) (hpq : p ≤ q) (hq2 : q < 2) (hu : 0 < u)
    (hL : 0 < L) (hsize : (m:ℝ)+(n:ℝ) ≤ Real.exp L)
    (hband : ∀ i j, B i j ≠ 0 → Real.exp (-2*u) ≤ |B i j|)
    (hsmall : ∀ i j, |B i j| ≤ Real.exp (-u))
    (hrows : ∀ i, ∑ j, |B i j|^(p/(p-1)) ≤ 1)
    (hcols : ∀ j, ∑ i, |B i j|^q ≤ 1)
    (hC : Real.log 5 + 8*(p/(p-1))*u ≤ C*(p/(p-1))*u)
    (hweak : ∀ j, (∑ i, |B i j|^(2*q/(2-q)))^(1/(2*q/(2-q))) ≤ Real.sqrt (1/L))
    (hD1 : ∀ x : Fin n → ℝ, (∑ j, |x j|^p ≤ 1) → ∑ i, (rowSquare B x i)^q ≤ 1)
    (hD2 : ∀ y : Fin m → ℝ, (∑ i, |y i|^(q/(q-1)) ≤ 1) →
      ∑ j, (rowSquare (fun j i => B i j) y j)^(p/(p-1)) ≤ 1) :
    let t := p/(p-1)
    let γ := max (gaussianMomentFactor q) (gaussianMomentFactor t)
    let G := fun w => matrixOperator p q (gaussianMatrix B w)
    Integrable G (stdGaussianE (m*n)) ∧
      (∫ w, G w ∂stdGaussianE (m*n)) ≤
      48*(t/(1-q/2))^(1/q) *
        (γ+3*Real.sqrt (1+(C*t*u+1)*Real.exp (-(1-q/2)*u))) := by
  intro t γ G
  have ht : 1 ≤ t := ((Real.holderConjugate_iff_eq_conjExponent hp).2
    (rfl : t = p/(p-1))).symm.lt.le
  have hq : 1 ≤ q := hp.le.trans hpq
  refine gaussian_band_operator_bound hm hn B hp hpq hq2 hu hL hsize hband hsmall hrows hcols hC
    (matrix_weak_variance_manuscript B hp hpq hq2 hL hweak) ?_ ?_
  · intro x hx
    obtain ⟨hi,he⟩ := gaussian_column_mean B x hq (hD1 x hx)
    exact ⟨hi,he.trans (le_max_left _ _)⟩
  · intro y hy
    obtain ⟨hi,he⟩ := gaussian_row_mean B y ht (hD2 y hy)
    exact ⟨hi,he.trans (le_max_right _ _)⟩

#print axioms stdGaussianE_coord_map
#print axioms stdGaussianE_coord_law
#print axioms stdGaussianE_coord_independent
#print axioms gaussian_fixed_output_mean
#print axioms gaussianMomentFactor_nonneg
#print axioms gaussian_column_mean
#print axioms gaussian_row_mean
#print axioms gaussian_band_normalized
end
end APSS
