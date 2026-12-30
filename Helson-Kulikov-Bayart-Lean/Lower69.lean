import Moment69
import Power69
import Round69
import Compare69
noncomputable section
namespace Helson
open Real MvPolynomial Filter Topology MeasureTheory
variable {m : ℕ} {a K : ℝ}

theorem lower69 (hm : 0 < m) (ha : 1 ≤ a) (hu : a ≤ 2) (h0 : 0 ≤ K)
    (hK : ∀ n : ℕ, 0 < n → ∀ P : MvPolynomial (Fin n) ℂ, P.IsHomogeneous m →
      (∑ j ∈ P.support, coeffMass64 (a-1) P j) ≤ K * (haarMass64 (2/a) P)^a) :
    exp (-10) * (m:ℝ)^(-(a-1)/2) ≤ K := by
  let k := ⌈(m:ℝ)/a⌉₊
  have hap := zero_lt_one.trans_le ha
  have hmk : (m:ℝ)/a ≤ k := Nat.le_ceil _
  have hk : 0 < k := by exact_mod_cast (lt_of_lt_of_le (by positivity : 0 < (m:ℝ)/a) hmk)
  have hf : 0 < (k.factorial:ℝ) := by exact_mod_cast k.factorial_pos
  have hb := rounded69 hm ha hu
  dsimp only at hb
  refine hb.trans ((div_le_iff₀ (Real.rpow_pos_of_pos hf _)).mpr ?_)
  have hl := kwapien_limit67 m (a-1)
  rw [show 1+(a-1) = a by ring] at hl
  apply le_of_tendsto hl
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  rw [normalized_mass69 hn,div_le_iff₀ (by positivity : 0 < (n:ℝ)^m)]
  refine (squarefree_part69 (power69 n m) (fun s hs => power_coeff69 s hs) ha).trans
    ((hK n hn _ (power_hom69 n m)).trans ?_)
  rw [mul_assoc,← moment_factor69 n m hk]
  apply mul_le_mul_of_nonneg_left _ h0
  refine (moment_bound69 n hm hk ha hmk).trans ?_
  have hp : 0 ≤ haarMass64 2 (power69 n k) :=
    integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _
  exact Real.rpow_le_rpow hp (power_sq69 n k) (by positivity)
#print axioms lower69
end Helson
