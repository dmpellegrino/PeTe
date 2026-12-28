module
public import APSS_GaussianNetBridge
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Real.Sqrt
public section
open scoped BigOperators NNReal
namespace APSS

/-- Supremum of bilinear Gaussian tests for any nonempty family of test pairs;
these may, for example, be all opposing vectors in the truncated unit ball. -/
noncomputable def gaussianTruncatedSup {m n : ℕ} {η : Type*}
    (B : Fin m → Fin n → ℝ) (x : η → Fin n → ℝ) (y : η → Fin m → ℝ)
    (w : EuclideanSpace ℝ (Fin (m*n))) : ℝ :=
    ⨆ k, |∑ ij : Fin m × Fin n, B ij.1 ij.2 * x k ij.2 * y k ij.1 * w (finProdFinEquiv ij)|

/-- Lipschitz property of the matrix test supremum, given the variance bound
in squared form. It works for non-finite families as well as grid families. -/
theorem gaussianTruncatedSup_lipschitz_of_energy {m n : ℕ} {η : Type*} [Nonempty η]
    (B : Fin m → Fin n → ℝ) (x : η → Fin n → ℝ) (y : η → Fin m → ℝ)
    (σ : ℝ≥0) (henergy : ∀ k, (∑ i, ∑ j, (B i j)^2 * (x k j)^2 * (y k i)^2) ≤ (σ:ℝ)^2) :
    LipschitzWith σ (gaussianTruncatedSup B x y) := by
  let b (k : η) (ij : Fin m × Fin n) := B ij.1 ij.2*x k ij.2*y k ij.1
  have hb (k : η) : (∑ ij, b k ij ^ 2) ≤ (σ:ℝ)^2 := by
    rw [Fintype.sum_prod_type]
    simp only [b, mul_pow]
    exact henergy k
  let F (w : EuclideanSpace ℝ (Fin (m*n))) (k : η) :=
    |∑ ij, b k ij * w (finProdFinEquiv ij)|
  have hcoeff (k : η) (r : Fin m × Fin n → ℝ) :
      |∑ ij, b k ij * r ij| ≤ (σ:ℝ) * Real.sqrt (∑ ij, r ij ^ 2) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    simp only [abs_mul]
    have h := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun ij => |b k ij|) (fun ij => |r ij|)
    simp only [sq_abs] at h
    apply h.trans
    apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
    rw [← Real.sqrt_sq (NNReal.coe_nonneg σ)]
    exact Real.sqrt_le_sqrt (hb k)
  have hbd (w : EuclideanSpace ℝ (Fin (m*n))) : BddAbove (Set.range (F w)) :=
    ⟨_, Set.forall_mem_range.mpr (fun k => hcoeff k (fun ij => w (finProdFinEquiv ij)))⟩
  have hone (u v : EuclideanSpace ℝ (Fin (m*n))) :
      (⨆ k, F u k)-(⨆ k, F v k) ≤ (σ:ℝ)*dist u v := by
    apply sub_le_iff_le_add.mpr
    apply ciSup_le
    intro k
    have hv := le_ciSup (hbd v) k
    have hd := hcoeff k (fun ij => u (finProdFinEquiv ij)-v (finProdFinEquiv ij))
    simp only [mul_sub, Finset.sum_sub_distrib] at hd
    rw [Equiv.sum_comp finProdFinEquiv (fun l => (u l-v l)^2)] at hd
    have hdist : dist u v = Real.sqrt (∑ l, (u l-v l)^2) := by
      simp only [EuclideanSpace.dist_eq, Real.dist_eq, sq_abs]
    rw [← hdist] at hd
    have hdiff : F u k-F v k ≤ (σ:ℝ)*dist u v := (abs_sub_abs_le_abs_sub _ _).trans hd
    linarith
  apply LipschitzWith.of_dist_le_mul
  intro u v
  rw [Real.dist_eq, abs_sub_le_iff]
  refine ⟨hone u v, ?_⟩
  rw [dist_comm u v]
  exact hone v u

/-- The concrete Gaussian supremum bound for the truncated tests of V68. Both
truncation exponents and the small-column estimate are part of the hypotheses. -/
theorem gaussianTruncatedSup_lipschitz {m n : ℕ} {η : Type*} [Nonempty η]
    (B : Fin m → Fin n → ℝ) (x : η → Fin n → ℝ) (y : η → Fin m → ℝ)
    (p v θ u h : ℝ) (hp : 0 < p) (hp2 : p < 2) (hv : 0 < v)
    (hθu : 0 ≤ θ*u) (hh : 1 ≤ h) (hρ : 1 ≤ 1/p+1/v)
    (hρ' : 1/p+1/v ≤ 3/2)
    (hx : ∀ k, ∑ j, |x k j|^p ≤ 1)
    (hxc : ∀ k j, |x k j|^p ≤ Real.exp (θ*u/2)/h)
    (hyc : ∀ k i, |y k i|^v ≤ Real.exp (θ*u/2)/h)
    (hcol : ∀ j, ∑ i, (B i j)^2 ≤ Real.exp (-2*θ*u)) :
    LipschitzWith ⟨Real.sqrt (Real.exp (-θ*u)/h),Real.sqrt_nonneg _⟩
      (gaussianTruncatedSup B x y) := by
  apply gaussianTruncatedSup_lipschitz_of_energy
  intro k
  change _ ≤ (Real.sqrt (Real.exp (-θ*u)/h))^2
  rw [Real.sq_sqrt (by positivity)]
  exact truncated_matrix_energy B (x k) (y k) p v θ u h hp hp2 hv hθu hh hρ hρ'
    (hx k) (hxc k) (hyc k) hcol

end APSS

#print axioms APSS.gaussianTruncatedSup_lipschitz_of_energy
#print axioms APSS.gaussianTruncatedSup_lipschitz
