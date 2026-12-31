import RosWeightedEntropy
import RosBinom
open Finset
namespace RosWeighted
noncomputable section

theorem rounding_array_count (R N : ℕ) (hR : 0 < R) (p M B : ℝ)
    (hp : 2 < p) (hM : 0 ≤ M) (hB : 0 < B) (l : ℕ → ℕ)
    (hl : ∀ j ∈ Ico R (R*2^N), (l j:ℝ) ≤ M*(j:ℝ)^(1-p)) :
    (∏ j ∈ Ico R (R*2^N), ((roundingPairAlphabet (B*((R:ℝ)/j)^2) B).card:ℝ)^(l j)) ≤
      Real.exp (roundingEntropyConstant p * M * (R:ℝ)^(2-p)) := by
  have hpos (j : ℕ) (hj : j ∈ Ico R (R*2^N)) :
      (0:ℝ) < (roundingPairAlphabet (B*((R:ℝ)/j)^2) B).card := by
    have hr : (0:ℝ) < R := by exact_mod_cast hR
    have hjR : (R:ℝ) ≤ j := by exact_mod_cast (mem_Ico.mp hj).1
    have hj0 : 0 < (j:ℝ) := hr.trans_le hjR
    have hd : 0 < B*((R:ℝ)/j)^2 := by positivity
    have hn := (roundingAlphabet_nonempty _ B hd hB.le).card_pos
    rw [roundingPairAlphabet,card_product,Nat.cast_mul]
    positivity
  calc
    _ = ∏ j ∈ Ico R (R*2^N),
      Real.exp ((l j:ℝ) * Real.log ((roundingPairAlphabet (B*((R:ℝ)/j)^2) B).card:ℝ)) := by
      apply prod_congr rfl
      intro j hj
      rw [Real.exp_nat_mul,Real.exp_log (hpos j hj)]
    _ = Real.exp (∑ j ∈ Ico R (R*2^N), (l j:ℝ) *
      Real.log ((roundingPairAlphabet (B*((R:ℝ)/j)^2) B).card:ℝ)) := by rw [Real.exp_sum]
    _ ≤ _ := Real.exp_le_exp.mpr (rounding_entropy R N hR p M B hp hM hB l hl)

/-- Numerical small-entry union bound, with C the entropy constant.
    A = C + p + 6 suffices for an exponential in hR. -/
theorem small_union_decay (M h : ℕ) (hM : 0 < M) (hh : 0 < h)
    (R p C A : ℝ) (hR : 1 ≤ R) (hp : 2 < p) (hC : 0 ≤ C)
    (hA : C+p+6 ≤ A) (hbudget : (M:ℝ)*R^(2-p) ≤ h*R)
    (hrow : (M:ℝ)/h ≤ R^(p-1)) (gamma : ℝ) (hg : 2*gamma ≤ 1) :
    Real.exp (C*M*R^(2-p)) * (Nat.choose M h:ℝ) * (4:ℝ)^h *
      Real.exp (-A*h*R+h*R^(2*gamma)) ≤ Real.exp (-(h:ℝ)*R) := by
  have hr0 : 0 < R := by linarith
  have hh0 : (0:ℝ) < h := by exact_mod_cast hh
  have hcount : (Nat.choose M h:ℝ) ≤ Real.exp ((h:ℝ)*(1+(p-1)*Real.log R)) := by
    apply (RosBinom.choose_le M h hM hh).trans
    have he : Real.exp 1 * (M:ℝ)/h ≤ Real.exp (1+(p-1)*Real.log R) := by
      rw [Real.exp_add,mul_div_assoc,mul_comm (p-1), ← Real.rpow_def_of_pos hr0]
      exact mul_le_mul_of_nonneg_left hrow (Real.exp_pos _).le
    exact (pow_le_pow_left₀ (by positivity) he h).trans_eq (Real.exp_nat_mul _ _).symm
  have hfour : (4:ℝ)^h = Real.exp ((h:ℝ)*Real.log 4) := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
  calc
    _ ≤ Real.exp (C*M*R^(2-p)) * Real.exp ((h:ℝ)*(1+(p-1)*Real.log R)) *
        Real.exp ((h:ℝ)*Real.log 4) * Real.exp (-A*h*R+h*R^(2*gamma)) := by
      rw [← hfour]
      gcongr
    _ ≤ _ := by
      simp only [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have h1 : C*M*R^(2-p) ≤ C*h*R := by
        nlinarith [mul_le_mul_of_nonneg_left hbudget hC]
      have h2 : Real.log R ≤ R-1 := Real.log_le_sub_one_of_pos hr0
      have h3 : Real.log 4 ≤ 3 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)]
      have h4 : R^(2*gamma) ≤ R := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hR hg
      have h5 : (h:ℝ)*(1+(p-1)*Real.log R) ≤ h*p*R := by
        apply (le_of_sub_nonneg)
        nlinarith [mul_nonneg (show 0 ≤ p-1 by linarith) (show 0 ≤ R-1-Real.log R by linarith),
          mul_nonneg hh0.le (show 0 ≤ p*R-(1+(p-1)*Real.log R) by nlinarith)]
      have h6 : (h:ℝ)*Real.log 4 ≤ 3*h*R := by
        nlinarith [mul_le_mul_of_nonneg_left h3 hh0.le,
          mul_nonneg hh0.le (show 0 ≤ R-1 by linarith)]
      have h7 := mul_le_mul_of_nonneg_left h4 hh0.le
      have h8 := mul_le_mul_of_nonneg_right hA (show 0 ≤ (h:ℝ)*R by positivity)
      nlinarith

#print axioms rounding_array_count
#print axioms small_union_decay
end
end RosWeighted
