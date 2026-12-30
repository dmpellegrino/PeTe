import Lower69
noncomputable section
namespace Helson
open Real MvPolynomial Filter Topology MeasureTheory
variable {m : ℕ} {a K : ℝ}

theorem bayart_lower69 (hm : 0 < m) (ha : 1 ≤ a) (hu : a ≤ 2) (h0 : 0 ≤ K)
    (hK : ∀ n : ℕ, 0 < n → ∀ P : MvPolynomial (Fin n) ℂ, P.IsHomogeneous m →
      haarMass64 2 P ≤ K * (haarMass64 (2/a) P)^a) :
    a^m * (exp (-10) * (m:ℝ)^(-(a-1)/2)) ≤ K := by
  let k := ⌈(m:ℝ)/a⌉₊
  have hap := zero_lt_one.trans_le ha
  have hmk : (m:ℝ)/a ≤ k := Nat.le_ceil _
  have hk : 0 < k := by exact_mod_cast (lt_of_lt_of_le (by positivity : 0 < (m:ℝ)/a) hmk)
  have hf : 0 < (k.factorial:ℝ) := by exact_mod_cast k.factorial_pos
  have hb := rounded69 hm ha hu
  dsimp only at hb
  refine (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ a^m)).trans ?_
  rw [← mul_div_assoc,mul_div_cancel₀ _ (by positivity : a^m ≠ 0)]
  refine (div_le_iff₀ (Real.rpow_pos_of_pos hf _)).mpr ?_
  have hl := kwapien_limit67 m (1-1)
  rw [sub_self,add_zero,one_pow,div_one] at hl
  apply le_of_tendsto hl
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have he := normalized_mass69 hn m 1
  rw [sub_self] at he
  rw [he,div_le_iff₀ (by positivity : 0 < (n:ℝ)^m)]
  have hs := squarefree_part69 (power69 n m) (fun s hs => power_coeff69 s hs) (le_refl (1:ℝ))
  rw [show (1:ℝ)-1 = 2/2-1 by norm_num,endpoint_two64] at hs
  refine hs.trans ((hK n hn _ (power_hom69 n m)).trans ?_)
  rw [mul_assoc,← moment_factor69 n m hk]
  apply mul_le_mul_of_nonneg_left _ h0
  refine (moment_bound69 n hm hk ha hmk).trans ?_
  have hp : 0 ≤ haarMass64 2 (power69 n k) :=
    integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _
  exact Real.rpow_le_rpow hp (power_sq69 n k) (by positivity)
#print axioms bayart_lower69
end Helson
