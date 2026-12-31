import RosWeightedRoundedFamily
import RosWeightedEntropyCount
import RosWeightedRiskSum
open Finset
namespace RosWeighted
noncomputable section

theorem small_union_strong_decay (M h : ℕ) (hM : 0 < M) (hh : 0 < h)
    (R p C A : ℝ) (hR : 1 ≤ R) (hp : 2 < p) (hC : 0 ≤ C)
    (hA : C+p+9 ≤ A) (hbudget : (M:ℝ)*R^(2-p) ≤ h*R)
    (hrow : (M:ℝ)/h ≤ R^(p-1)) (gamma : ℝ) (hg : 2*gamma ≤ 1) :
    Real.exp (C*M*R^(2-p)) * (Nat.choose M h:ℝ) * (4:ℝ)^h *
      Real.exp (-A*h*R+h*R^(2*gamma)) ≤ Real.exp (-4*(h:ℝ)*R) := by
  have h1 := small_union_decay M h hM hh R p C (A-3) hR hp hC
    (by linarith) hbudget hrow gamma hg
  have he : -A*h*R+h*R^(2*gamma) =
      -(A-3)*h*R+h*R^(2*gamma)+(-3*h*R) := by ring
  rw [he,Real.exp_add,← mul_assoc]
  exact (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le).trans_eq (by rw [← Real.exp_add]; congr 1; ring)

theorem small_risk_sum (N : ℕ) (h : ℕ → ℕ) (hh : ∀ k, 0 < h k) :
    ∑ k ∈ range N, Real.exp (-4*(h k:ℝ)*(2:ℝ)^k) ≤ 1/15 := by
  have he : Real.exp (-4) ≤ (1/16:ℝ) := by
    have ht : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
    have hp := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) ht 4
    rw [← Real.exp_nat_mul] at hp
    norm_num at hp
    rw [Real.exp_neg]
    simpa only [one_div] using (inv_le_inv₀ (by positivity) (by norm_num)).mpr hp
  have hpoint (k : ℕ) : Real.exp (-4*(h k:ℝ)*(2:ℝ)^k) ≤ (1/16:ℝ)^(k+1) := by
    have hk : k+1 ≤ (2:ℕ)^k := by
      induction k with
      | zero => norm_num
      | succ k ih => rw [pow_succ]; omega
    have hh' : (1:ℝ) ≤ h k := by exact_mod_cast hh k
    have hk' : (k:ℝ)+1 ≤ (2:ℝ)^k := by exact_mod_cast hk
    have hm : (k:ℝ)+1 ≤ (h k:ℝ)*(2:ℝ)^k := by
      exact hk'.trans (by nlinarith [mul_nonneg (sub_nonneg.mpr hh') (show (0:ℝ) ≤ 2^k by positivity)])
    calc
      _ ≤ Real.exp ((k+1:ℕ)*(-4)) := Real.exp_le_exp.mpr (by push_cast; linarith)
      _ = (Real.exp (-4))^(k+1) := Real.exp_nat_mul _ _
      _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le he _
  calc
    _ ≤ ∑ k ∈ range N, (1/16:ℝ)^(k+1) := sum_le_sum fun k _ => hpoint k
    _ = (1/16:ℝ)*(∑ k ∈ range N, (1/16:ℝ)^k) := by
      rw [mul_sum]; apply sum_congr rfl; intro k hk; rw [pow_succ,mul_comm]
    _ ≤ _ := by
      have hh := geom_sum_uniform (by norm_num : (0:ℝ) ≤ 1/16) (by norm_num : (1/16:ℝ)<1) N
      linarith

theorem critical_row_count (M : ℕ) (hM : 0 < M) (R p : ℝ) (hR : 1 ≤ R) (hp : 2 < p) :
    let h := ⌈(M:ℝ)*R^(1-p)⌉₊
    0 < h ∧ h ≤ M ∧ (M:ℝ)*R^(2-p) ≤ h*R ∧ (M:ℝ)/h ≤ R^(p-1) := by
  dsimp
  let h := ⌈(M:ℝ)*R^(1-p)⌉₊
  have hr0 : 0 < R := by linarith
  have hM0 : (0:ℝ) < M := by exact_mod_cast hM
  have hpos : 0 < (M:ℝ)*R^(1-p) := mul_pos hM0 (Real.rpow_pos_of_pos hr0 _)
  have hceil : (M:ℝ)*R^(1-p) ≤ (h:ℝ) := Nat.le_ceil _
  have hh : 0 < h := by exact_mod_cast hpos.trans_le hceil
  have hcap : h ≤ M := Nat.ceil_le.mpr (by
    have h1 : R^(1-p) ≤ 1 := by
      simpa using Real.rpow_le_rpow_of_exponent_le hR (show 1-p ≤ 0 by linarith)
    nlinarith [mul_le_mul_of_nonneg_left h1 hM0.le])
  refine ⟨hh,hcap,?_,?_⟩
  · have h1 := mul_le_mul_of_nonneg_right hceil hr0.le
    rw [show 2-p = (1-p)+1 by ring, Real.rpow_add_one hr0.ne']
    linarith
  · apply (div_le_iff₀ (by exact_mod_cast hh : (0:ℝ)<h)).mpr
    have hh' := mul_le_mul_of_nonneg_right hceil (Real.rpow_nonneg hr0.le (p-1))
    rw [mul_assoc,← Real.rpow_add hr0,show 1-p+(p-1)=0 by ring,Real.rpow_zero,mul_one] at hh'
    linarith

#print axioms small_union_strong_decay
#print axioms small_risk_sum
#print axioms critical_row_count
end
end RosWeighted
