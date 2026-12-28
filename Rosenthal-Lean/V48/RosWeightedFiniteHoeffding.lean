import RosWeightedRealTail
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
open Finset
namespace RosWeighted
noncomputable section

theorem finite_centered_hoeffding {Ω : Type} (S : Finset Ω) (f : Ω → ℝ)
    (b t : ℝ) (hb : 0 ≤ b) (hbound : ∀ x ∈ S, |f x| ≤ b)
    (hcenter : ∑ x ∈ S, f x = 0) :
    ∑ x ∈ S, Real.exp (t*f x) ≤ (S.card:ℝ)*Real.exp (t^2*b^2/2) := by
  classical
  rcases eq_or_lt_of_le hb with hzero | hb'
  · have h0 : ∀ x ∈ S, f x = 0 := by
      intro x hx
      have h := hbound x hx
      rw [← hzero] at h
      exact abs_eq_zero.mp (le_antisymm h (abs_nonneg _))
    rw [← hzero]
    simp only [mul_zero,zero_pow (by decide : 2 ≠ 0),zero_div,Real.exp_zero,mul_one]
    have he : (∑ x ∈ S, Real.exp (t*f x)) = ∑ x ∈ S, (1:ℝ) := sum_congr rfl (fun x hx => by simp [h0 x hx])
    rw [he]
    simp
  · have hp (x : Ω) (hx : x ∈ S) :
        Real.exp (t*f x) ≤ Real.cosh (t*b)+(f x/b)*Real.sinh (t*b) := by
      have hh : |f x/b| ≤ 1 := by
        rw [abs_div,abs_of_pos hb']
        exact (div_le_one hb').mpr (hbound x hx)
      have he := Real.exp_mul_le_cosh_add_mul_sinh hh (t*b)
      have heq : (f x/b)*(t*b)=t*f x := by field_simp; ring
      rwa [heq] at he
    calc
      _ ≤ ∑ x ∈ S, (Real.cosh (t*b)+(f x/b)*Real.sinh (t*b)) := sum_le_sum hp
      _ = (S.card:ℝ)*Real.cosh (t*b) := by
        rw [sum_add_distrib,← sum_mul,← sum_div,hcenter]
        simp [nsmul_eq_mul]
      _ ≤ _ := by
        simpa [mul_pow] using mul_le_mul_of_nonneg_left (Real.cosh_le_exp_half_sq (t*b)) (Nat.cast_nonneg S.card)

/-- One conditional Hoeffding step. The finite label specifies the past;
the preceding statistic is constant and the next increment is centered
on each fiber. -/
theorem finite_conditional_hoeffding {Ω L : Type} [Fintype Ω] [Fintype L] [DecidableEq L]
    (label : Ω → L) (g : L → ℝ) (d : Ω → ℝ) (b t : ℝ) (hb : 0 ≤ b)
    (hbound : ∀ x, |d x| ≤ b)
    (hcenter : ∀ a, ∑ x ∈ univ.filter (fun x => label x = a), d x = 0) :
    ∑ x : Ω, Real.exp (t*(g (label x)+d x)) ≤
      Real.exp (t^2*b^2/2)*(∑ x : Ω, Real.exp (t*g (label x))) := by
  classical
  have hf (f : Ω → ℝ) :
      (∑ x : Ω, f x) = ∑ a : L, ∑ x ∈ univ.filter (fun x => label x = a), f x := by
    simpa using (sum_fiberwise_eq_sum_filter (univ : Finset Ω) (univ : Finset L) label f).symm
  rw [hf (fun x => Real.exp (t*(g (label x)+d x))), hf (fun x => Real.exp (t*g (label x))),mul_sum]
  apply sum_le_sum
  intro a ha
  let S := univ.filter (fun x : Ω => label x = a)
  have h := finite_centered_hoeffding S d b t hb (fun x _ => hbound x) (hcenter a)
  have he : (∑ x ∈ S, Real.exp (t*(g (label x)+d x))) =
      Real.exp (t*g a)*(∑ x ∈ S, Real.exp (t*d x)) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro x hx
    rw [(mem_filter.mp hx).2,mul_add,Real.exp_add]
  have he' : (∑ x ∈ S, Real.exp (t*g (label x))) = (S.card:ℝ)*Real.exp (t*g a) := by
    have h1 : (∑ x ∈ S, Real.exp (t*g (label x))) = ∑ x ∈ S, Real.exp (t*g a) :=
      sum_congr rfl (fun x hx => by rw [(mem_filter.mp hx).2])
    rw [h1,sum_const,nsmul_eq_mul]
  change (∑ x ∈ S, Real.exp (t*(g (label x)+d x))) ≤
    Real.exp (t^2*b^2/2)*(∑ x ∈ S, Real.exp (t*g (label x)))
  rw [he,he']
  exact (mul_le_mul_of_nonneg_left h (Real.exp_pos _).le).trans_eq (by ring)

#print axioms finite_centered_hoeffding
#print axioms finite_conditional_hoeffding
end
end RosWeighted
