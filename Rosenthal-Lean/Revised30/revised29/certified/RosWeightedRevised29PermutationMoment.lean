import RosWeightedRevised29PermutationProduct
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

open Finset
namespace RosWeighted
noncomputable section

def revised29Mean {I : Type*} [Fintype I] (f : I → ℝ) : ℝ :=
    (∑ i, f i)/(Fintype.card I:ℝ)

theorem revised29Mean_mono {I : Type*} [Fintype I] {f g : I → ℝ}
    (h : ∀ i, f i ≤ g i) : revised29Mean f ≤ revised29Mean g :=
  div_le_div_of_nonneg_right (sum_le_sum fun i _ => h i) (Nat.cast_nonneg _)

theorem revised29Mean_add {I : Type*} [Fintype I] (f g : I → ℝ) :
    revised29Mean (fun i => f i+g i) = revised29Mean f + revised29Mean g := by
  simp [revised29Mean,sum_add_distrib,add_div]

theorem revised29Mean_mul {I : Type*} [Fintype I] (a : ℝ) (f : I → ℝ) :
    revised29Mean (fun i => a*f i) = a*revised29Mean f := by
  unfold revised29Mean
  rw [← mul_sum,mul_div_assoc]

theorem revised29Mean_const {I : Type*} [Fintype I] [Nonempty I] (a : ℝ) :
    revised29Mean (fun _ : I => a) = a := by
  have h : (Fintype.card I:ℝ) ≠ 0 := by exact_mod_cast (Fintype.card_pos.ne' : Fintype.card I ≠ 0)
  simp [revised29Mean,sum_const,nsmul_eq_mul,mul_div_cancel_left₀,h]

theorem revised29Mean_sum_comm {I J : Type*} [Fintype I] [Fintype J] (f : I → J → ℝ) :
    revised29Mean (fun i => ∑ j, f i j) = ∑ j, revised29Mean (fun i => f i j) := by
  rw [revised29Mean,sum_comm,sum_div]
  rfl

/-- A rough exponential majorant adequate for all real powers. -/
theorem revised29_rpow_exp_bound {t r : ℝ} (ht : 0 ≤ t) (hr : 0 ≤ r) :
    t^r ≤ Real.exp (r*t) := by
  rcases eq_or_lt_of_le ht with rfl | ht'
  · rcases eq_or_lt_of_le hr with rfl | hr'
    · simp
    · rw [Real.zero_rpow hr'.ne',mul_zero,Real.exp_zero]
      norm_num
  · rw [Real.rpow_def_of_pos ht']
    apply Real.exp_le_exp.mpr
    have h := Real.log_le_sub_one_of_pos ht'
    nlinarith [mul_le_mul_of_nonneg_left h hr]

theorem revised29_exp_unit_chord {z r : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1) :
    Real.exp (r*z) ≤ 1+(Real.exp r-1)*z := by
  have h := convexOn_exp.2 (Set.mem_univ (0:ℝ)) (Set.mem_univ r)
      (show 0 ≤ 1-z by linarith) hz (by ring : (1-z)+z=1)
  simp only [smul_eq_mul,mul_zero,zero_add,Real.exp_zero,mul_one] at h
  rw [mul_comm z r] at h
  linarith

variable {X : Type} [Fintype X] [DecidableEq X] [Nonempty X]

/-- MGF for arbitrary nonnegative comonotone bounded row functions evaluated
along a uniformly random permutation. -/
theorem revised29_permutation_bounded_mgf (b : X → ℝ)
    (v : X → X → ℝ) (hv : ∀ i x, 0 ≤ v i x) (hv1 : ∀ i x, v i x ≤ 1)
    (hmono : ∀ i x y, b x ≤ b y → v i x ≤ v i y)
    (r : ℝ) (hr : 0 ≤ r) :
    revised29Mean (fun σ : Equiv.Perm X => Real.exp (r*(∑ i, v i (σ i)))) ≤
      Real.exp ((Real.exp r-1)*(∑ i, revised29Mean (v i))) := by
  let C := Real.exp r-1
  have hC : 0 ≤ C := sub_nonneg.mpr (Real.one_le_exp hr)
  let g := fun i x => Real.exp (r*v i x)
  have hg0 : ∀ i x, 0 ≤ g i x := fun _ _ => (Real.exp_pos _).le
  have hgm : ∀ i x y, b x ≤ b y → g i x ≤ g i y :=
    fun i x y h => Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hmono i x y h) hr)
  have hprod := revised29_permutation_monotone_product (univ : Finset X) b g hg0 hgm
  change revised29Mean (fun σ : Equiv.Perm X => ∏ i, g i (σ i)) ≤
    ∏ i, revised29Mean (g i) at hprod
  have hpoint (i : X) : revised29Mean (g i) ≤ Real.exp (C*revised29Mean (v i)) := by
    calc
      _ ≤ revised29Mean (fun x => 1+C*v i x) := revised29Mean_mono
        (fun x => revised29_exp_unit_chord (hv i x) (hv1 i x))
      _ = 1+C*revised29Mean (v i) := by
        rw [revised29Mean_add,revised29Mean_const,revised29Mean_mul]
      _ ≤ _ := by simpa [add_comm] using Real.add_one_le_exp (C*revised29Mean (v i))
  have hprod' := prod_le_prod (fun i (_ : i ∈ univ) =>
      show 0 ≤ revised29Mean (g i) from
        div_nonneg (sum_nonneg fun x _ => hg0 i x) (Nat.cast_nonneg _))
    (fun i _ => hpoint i)
  have hf : ∀ σ : Equiv.Perm X, Real.exp (r*(∑ i, v i (σ i))) = ∏ i, g i (σ i) := by
    intro σ
    rw [mul_sum,Real.exp_sum]
  simp_rw [hf]
  calc
    _ ≤ ∏ i, revised29Mean (g i) := hprod
    _ ≤ ∏ i, Real.exp (C*revised29Mean (v i)) := hprod'
    _ = _ := by rw [← Real.exp_sum,← mul_sum]


/-- A weighted form of the previous bound. A single nonnegative monotone
factor may be inserted at a fixed row. -/
theorem revised29_permutation_weighted_mgf (b : X → ℝ)
    (v : X → X → ℝ) (hv : ∀ i x, 0 ≤ v i x) (hv1 : ∀ i x, v i x ≤ 1)
    (hmono : ∀ i x y, b x ≤ b y → v i x ≤ v i y)
    (f : X → ℝ) (hf : ∀ x, 0 ≤ f x)
    (hfm : ∀ x y, b x ≤ b y → f x ≤ f y)
    (j : X) (r : ℝ) (hr : 0 ≤ r) :
    revised29Mean (fun σ : Equiv.Perm X => f (σ j) *
      Real.exp (r*(∑ i, v i (σ i)))) ≤
      (Real.exp r*revised29Mean f) *
      Real.exp ((Real.exp r-1)*(∑ i, revised29Mean (v i))) := by
  classical
  let C := Real.exp r-1
  have hC : 0 ≤ C := sub_nonneg.mpr (Real.one_le_exp hr)
  let g : X → X → ℝ := fun i x => (if i=j then f x else 1)*Real.exp (r*v i x)
  have hg0 : ∀ i x, 0 ≤ g i x := by
    intro i x
    dsimp [g]
    split
    · exact mul_nonneg (hf x) (Real.exp_pos _).le
    · positivity
  have hgm : ∀ i x y, b x ≤ b y → g i x ≤ g i y := by
    intro i x y hxy
    dsimp [g]
    have h := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hmono i x y hxy) hr)
    split
    · exact mul_le_mul (hfm x y hxy) h (Real.exp_pos _).le (hf _)
    · simpa using h
  have hprod := revised29_permutation_monotone_product (univ : Finset X) b g hg0 hgm
  change revised29Mean (fun σ : Equiv.Perm X => ∏ i, g i (σ i)) ≤
    ∏ i, revised29Mean (g i) at hprod
  let A := Real.exp r*revised29Mean f
  have hA : 0 ≤ A := by
    unfold A revised29Mean
    exact mul_nonneg (Real.exp_pos _).le (div_nonneg (sum_nonneg fun i _ => hf i) (Nat.cast_nonneg _))
  let m : X → ℝ := fun i => if i=j then A else 1
  have hpoint (i : X) : revised29Mean (g i) ≤ m i*Real.exp (C*revised29Mean (v i)) := by
    by_cases hi : i=j
    · subst i
      have hh : revised29Mean (g j) ≤ revised29Mean (fun x => Real.exp r*f x) :=
        revised29Mean_mono fun x => by
          simp only [g,if_pos rfl]
          rw [mul_comm (Real.exp r)]
          exact mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (by simpa using mul_le_mul_of_nonneg_left (hv1 j x) hr)) (hf x)
      rw [revised29Mean_mul] at hh
      refine hh.trans ?_
      simp only [m,if_pos rfl]
      have hm0 : 0 ≤ revised29Mean (v j) :=
        div_nonneg (sum_nonneg fun x _ => hv j x) (Nat.cast_nonneg _)
      exact le_mul_of_one_le_right hA (Real.one_le_exp (mul_nonneg hC hm0))
    · calc
        _ = revised29Mean (fun x => Real.exp (r*v i x)) := by simp [g,hi]
        _ ≤ revised29Mean (fun x => 1+C*v i x) := revised29Mean_mono
           (fun x => revised29_exp_unit_chord (hv i x) (hv1 i x))
        _ = 1+C*revised29Mean (v i) := by
          rw [revised29Mean_add,revised29Mean_const,revised29Mean_mul]
        _ ≤ _ := by
          simpa [m,hi,add_comm] using Real.add_one_le_exp (C*revised29Mean (v i))
  have hprod' := prod_le_prod (fun i (_ : i ∈ univ) =>
      show 0 ≤ revised29Mean (g i) from
        div_nonneg (sum_nonneg fun x _ => hg0 i x) (Nat.cast_nonneg _))
    (fun i _ => hpoint i)
  have hf' : ∀ σ : Equiv.Perm X, f (σ j)*Real.exp (r*(∑ i, v i (σ i))) =
      ∏ i, g i (σ i) := by
    intro σ
    rw [mul_sum,Real.exp_sum]
    simp only [g,prod_mul_distrib]
    congr 1
    rw [prod_eq_single j]
    · simp
    · intro i hi hij
      simp [hij]
    · simp
  simp_rw [hf']
  calc
    _ ≤ ∏ i, revised29Mean (g i) := hprod
    _ ≤ ∏ i, m i*Real.exp (C*revised29Mean (v i)) := hprod'
    _ = _ := by
      rw [prod_mul_distrib,← Real.exp_sum,← mul_sum]
      have hm : (∏ i, m i) = A := by simp [m]
      rw [hm]

#print axioms revised29_permutation_bounded_mgf
#print axioms revised29_permutation_weighted_mgf

end
end RosWeighted
