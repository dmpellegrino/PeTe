module
public import APSS_RademacherBounds
import all APSS_RademacherMoments
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

public section
open scoped BigOperators
namespace APSS

/-- Moment-generating function estimate, using Mathlib's cosh bound. -/
theorem rad_exp_bound (n : ℕ) (b : Fin n → ℝ) :
    radMean n (fun σ => Real.exp (∑ i, radSign (σ i)*b i)) ≤
      Real.exp ((∑ i, (b i)^2)/2) := by
  induction n with
  | zero => simp [radMean]
  | succ n ih =>
    rw [radMean_split]
    simp only [Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, radSign, if_true,
      Bool.false_eq_true, if_false, one_mul, neg_one_mul]
    have he (σ : Fin n → Bool) :
        (Real.exp ((∑ i : Fin n, (if σ i then (1:ℝ) else -1)*b i.castSucc)+b (Fin.last n))+
         Real.exp ((∑ i : Fin n, (if σ i then (1:ℝ) else -1)*b i.castSucc)+ -b (Fin.last n)))/2 =
        Real.cosh (b (Fin.last n))*Real.exp (∑ i : Fin n, radSign (σ i)*b i.castSucc) := by
      unfold radSign
      rw [Real.exp_add, Real.exp_add, Real.cosh_eq]
      ring
    simp_rw [he]
    rw [radMean_mul]
    calc
      _ ≤ Real.cosh (b (Fin.last n))*Real.exp ((∑ i : Fin n, (b i.castSucc)^2)/2) :=
        mul_le_mul_of_nonneg_left (ih (fun i => b i.castSucc)) (Real.cosh_pos _).le
      _ ≤ Real.exp ((b (Fin.last n))^2/2)*Real.exp ((∑ i : Fin n, (b i.castSucc)^2)/2) :=
        mul_le_mul_of_nonneg_right (Real.cosh_le_exp_half_sq _) (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; ring

#print axioms rad_exp_bound
end APSS
