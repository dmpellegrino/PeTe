module
public import APSS_KhintchineLower
import all APSS_RademacherMoments
public import Mathlib.Analysis.MeanInequalities

public section
open scoped BigOperators
namespace APSS

theorem radSign_abs (b : Bool) : |radSign b| = 1 := by
  cases b <;> norm_num [radSign]

/-- Deterministic comparison of one square-function power sum with the
matrix norm, using the lower Khintchine estimate just certified. -/
theorem square_comparison_signs {m n : ℕ} (A : Fin m → Fin n → ℝ)
    (x : Fin n → ℝ) (q : ℝ) (hq : 1 ≤ q) (M : ℝ) (hM : 0 ≤ M)
    (h : ∀ σ : Fin n → Bool,
      (∑ i, |∑ j, A i j*(radSign (σ j)*x j)|^q) ≤ M^q) :
    (∑ i, (∑ j, (A i j*x j)^2)^(q/2)) ≤ (M/khLower)^q := by
  have hrow (i : Fin m) :=
    rad_lower_moment n (fun j => A i j*x j) q hq
  have he (σ : Fin n → Bool) (i : Fin m) :
      (∑ j, radSign (σ j)*(A i j*x j)) = ∑ j, A i j*(radSign (σ j)*x j) := by
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hsum : khLower^q * (∑ i, (∑ j, (A i j*x j)^2)^(q/2)) ≤ M^q := by
    calc
      _ = ∑ i, khLower^q*(∑ j, (A i j*x j)^2)^(q/2) := by rw [Finset.mul_sum]
      _ ≤ ∑ i, radMean n (fun σ => |∑ j, radSign (σ j)*(A i j*x j)|^q) :=
        Finset.sum_le_sum fun i _ => hrow i
      _ = radMean n (fun σ => ∑ i, |∑ j, A i j*(radSign (σ j)*x j)|^q) := by
        rw [radMean_sum]
        simp_rw [he]
      _ ≤ radMean n (fun _ => M^q) := radMean_mono h
      _ = M^q := radMean_const _ _
  rw [Real.div_rpow hM khLower_pos.le]
  apply (le_div_iff₀ (Real.rpow_pos_of_pos khLower_pos q)).2
  simpa only [mul_comm] using hsum

/-- Finite p: power-sum form of the first inequality in Lemma comparison.
The signed unit vector is still in the unit ball. -/
theorem square_comparison_finite_p {m n : ℕ} (A : Fin m → Fin n → ℝ)
    (p q M : ℝ) (hq : 1 ≤ q) (hM : 0 ≤ M)
    (hA : ∀ x : Fin n → ℝ, (∑ j, |x j|^p) ≤ 1 →
      (∑ i, |∑ j, A i j*x j|^q) ≤ M^q)
    (x : Fin n → ℝ) (hx : (∑ j, |x j|^p) ≤ 1) :
    (∑ i, (∑ j, (A i j*x j)^2)^(q/2)) ≤ (M/khLower)^q := by
  apply square_comparison_signs A x q hq M hM
  intro σ
  apply hA
  simpa only [abs_mul, radSign_abs, one_mul] using hx

/-- Infinite p: the same comparison for the supremum-norm unit ball. -/
theorem square_comparison_infty_p {m n : ℕ} (A : Fin m → Fin n → ℝ)
    (q M : ℝ) (hq : 1 ≤ q) (hM : 0 ≤ M)
    (hA : ∀ x : Fin n → ℝ, (∀ j, |x j| ≤ 1) →
      (∑ i, |∑ j, A i j*x j|^q) ≤ M^q)
    (x : Fin n → ℝ) (hx : ∀ j, |x j| ≤ 1) :
    (∑ i, (∑ j, (A i j*x j)^2)^(q/2)) ≤ (M/khLower)^q := by
  apply square_comparison_signs A x q hq M hM
  intro σ
  apply hA
  intro j
  simpa only [abs_mul, radSign_abs, one_mul] using hx j

#print axioms radSign_abs
#print axioms square_comparison_signs
#print axioms square_comparison_finite_p
#print axioms square_comparison_infty_p
end APSS
