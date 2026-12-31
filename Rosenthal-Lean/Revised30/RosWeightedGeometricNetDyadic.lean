import RosWeightedGeometricNetSampleRows
open Finset
namespace RosWeighted
noncomputable section

theorem dyadic_truncation_choice (p H C H₀ δ : ℝ) (hp : 2 < p) (hH : 0 < H)
    (hC : 0 ≤ C) (hδ : 0 < δ) :
    ∃ m : ℕ, H₀ ≤ H*((2:ℝ)^m)^(1-rosenthalGamma p) ∧
      C*((2:ℝ)^m)^(1-p*rosenthalGamma p) ≤ δ := by
  obtain ⟨hg,hg2,hpg⟩ := rosenthalGamma_bounds p hp
  let b := (2:ℝ)^(1-rosenthalGamma p)
  let a := (2:ℝ)^(1-p*rosenthalGamma p)
  have hb : 1 < b := Real.one_lt_rpow (by norm_num) (by linarith)
  have ha : a < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have ha0 : 0 ≤ a := Real.rpow_nonneg (by norm_num) _
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (H₀/H) hb
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one (show 0 < δ/(C+1) by positivity) ha
  have he (r : ℝ) (m : ℕ) : ((2:ℝ)^m)^r = ((2:ℝ)^r)^m := by
    rw [← Real.rpow_natCast,← Real.rpow_mul (by norm_num : (0:ℝ)≤2),mul_comm (m:ℝ),
      Real.rpow_mul (by norm_num : (0:ℝ)≤2),Real.rpow_natCast]
  refine ⟨max n k,?_,?_⟩
  · rw [he]
    change H₀ ≤ H*b^(max n k)
    have h1 := (div_lt_iff₀ hH).mp hn
    have h2 := pow_le_pow_right₀ hb.le (le_max_left n k)
    exact (by simpa [mul_comm] using h1.le : H₀ ≤ H*b^n).trans (mul_le_mul_of_nonneg_left h2 hH.le)
  · rw [he]
    change C*a^(max n k) ≤ δ
    have h1 := pow_le_pow_of_le_one ha0 ha.le (le_max_right n k)
    have hh := (lt_div_iff₀ (by positivity : 0 < C+1)).mp hk
    have h2 := mul_le_mul_of_nonneg_left h1 hC
    have h3 : 0 ≤ a^k := pow_nonneg ha0 _
    linarith

#print axioms dyadic_truncation_choice
end
end RosWeighted
