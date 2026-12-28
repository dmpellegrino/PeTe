import RosWeightedGeometricNetLists
open Finset
namespace RosWeighted
noncomputable section

theorem length_sum_from_small_budget (p : ℝ) (hp : 2 < p) (M J : ℕ) (hM : 0 < M)
    (l : Fin J → ℕ) (hl : ∀ j, 0 < l j) (hd : ∀ j, l j ∣ M) (c : ℝ)
    (hbudget : ∑ j, ((l j:ℝ)/M)^(1/(p-1)) ≤ c) :
    ((∑ j, l j : ℕ):ℝ) ≤ c*M := by
  have hm0 : (0:ℝ) < M := by exact_mod_cast hM
  have hh : (∑ j, (l j:ℝ)/M) ≤ c := by
    refine (sum_le_sum fun j _ => ?_).trans hbudget
    have h1 : (l j:ℝ)/M ≤ 1 := (div_le_one hm0).mpr (by exact_mod_cast Nat.le_of_dvd hM (hd j))
    have h0 : 0 < (l j:ℝ)/M := div_pos (by exact_mod_cast hl j) hm0
    have he : 1/(p-1) ≤ 1 := (div_le_iff₀ (by linarith : 0 < p-1)).mpr (by linarith)
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge h0 h1 he
  rw [← sum_div,div_le_iff₀ hm0,← Nat.cast_sum] at hh
  exact hh

theorem geometric_net_budget (rho kappa : ℝ) (hrho : 0 < rho) (hk : 0 < kappa) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧
      ∀ M d : ℕ, 0 < d → (d:ℝ) ≤ c*M →
        (1+2/rho)^(2*d)*(2*Real.exp (-kappa*M)) ≤ 1/4 := by
  let B := 1+2/rho
  have B1 : 1 ≤ B := by dsimp [B]; linarith [div_nonneg (show 0 ≤ (2:ℝ) by norm_num) hrho.le]
  have B0 : 0 ≤ B := by linarith
  let c := min 1 (kappa/(4*B+16))
  have cpos : 0 < c := lt_min zero_lt_one (by positivity)
  have cle : c ≤ 1 := min_le_left _ _
  have hc : c*(4*B+16) ≤ kappa := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  refine ⟨c,cpos,cle,?_⟩
  intro M d hd hdM
  have hM0 : 0 ≤ (M:ℝ) := Nat.cast_nonneg _
  have h1d : (1:ℝ) ≤ d := by exact_mod_cast hd
  have h2 : 2*B*(d:ℝ) ≤ (kappa*M)/2 := by
    calc
      _ ≤ 2*B*(c*M) := mul_le_mul_of_nonneg_left hdM (by positivity)
      _ ≤ c*(4*B+16)*M/2 := by
        have hh : 0 ≤ c*(M:ℝ) := by positivity
        linarith [show c*(4*B+16)*M/2=2*B*(c*M)+8*(c*M) by ring]
      _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc hM0) (by norm_num)
  have h8 : 8 ≤ (kappa*M)/2 := by
    have h := mul_le_mul_of_nonneg_right hc hM0
    have hh : 1 ≤ c*(M:ℝ) := h1d.trans hdM
    have h' : 0 ≤ c*B*(M:ℝ) := by positivity
    nlinarith
  have hbexp : B ≤ Real.exp B := by linarith [Real.add_one_le_exp B]
  have hpow : B^(2*d) ≤ Real.exp (2*B*d) := by
    refine (pow_le_pow_left₀ B0 hbexp _).trans_eq ?_
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  change B^(2*d)*(2*Real.exp (-kappa*M)) ≤ _
  calc
    _ ≤ Real.exp (2*B*d)*(2*Real.exp (-kappa*M)) :=
      mul_le_mul_of_nonneg_right hpow (by positivity)
    _ = 2*Real.exp (2*B*d-kappa*M) := by
      rw [show 2*B*(d:ℝ)-kappa*M=2*B*d+(-kappa*M) by ring,Real.exp_add]
      ring
    _ ≤ 2*Real.exp (-8) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply Real.exp_le_exp.mpr
      calc
        _ ≤ kappa*(M:ℝ)/2-kappa*M := sub_le_sub_right h2 _
        _ = -(kappa*(M:ℝ)/2) := by ring
        _ ≤ -8 := neg_le_neg h8
    _ ≤ 1/4 := by
      rw [Real.exp_neg]
      have he : (8:ℝ) ≤ Real.exp 8 := by linarith [Real.add_one_le_exp (8:ℝ)]
      have h := (inv_le_inv₀ (Real.exp_pos 8) (show (0:ℝ)<8 by norm_num)).mpr he
      linarith

#print axioms length_sum_from_small_budget
#print axioms geometric_net_budget
end
end RosWeighted
