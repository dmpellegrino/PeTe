import RealNormD
import RealLowerD
import ScaleD
namespace TypicalBH
open Real Filter Topology MeasureTheory Radial
noncomputable section
abbrev VecD (m n : ℕ) := EuclideanSpace ℝ ↥(full m n)

def numeratorD {m n : ℕ} (a : VecD m n) :=
  let q := 2*(m:ℝ)/(m+1)
  (∑ i, |a i|^q)^(1/q) / √((full m n).card:ℝ)

theorem numeratorControlD {n : ℕ} (hn : 2 ≤ n) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ a : VecD m n,
    |‖a‖^2 / ((full m n).card:ℝ) - 1| ≤ min (ε/4) (1/2) →
    |numeratorD a - 1| ≤ ε := by
  let _ : NeZero n := ⟨by omega⟩
  have hd : 0 < min (ε/4) (1/2) := lt_min (by positivity) (by norm_num)
  filter_upwards [eventually_gt_atTop (0:ℕ),(rootFixed n (by omega)).eventually
    (gt_mem_nhds (show (1:ℝ) < 1+min (ε/4) (1/2) by linarith))] with m hm hk
  intro a ha
  have eq : √(∑ i, (a i)^2) = ‖a‖ := by
    conv_rhs => rw [← sqrt_sq (norm_nonneg a),PiLp.norm_sq_eq_of_L2]
    simp [Real.norm_eq_abs,sq_abs]
  have h1 := realLowerD hm (fun i => a i)
  have h2 := realNormD hm (fun i => a i)
  dsimp only at h1 h2
  rw [eq] at h1
  rw [eq,Fintype.card_coe] at h2
  refine nearD (u := ‖a‖ / √((full m n).card:ℝ))
    (k := ((full m n).card:ℝ)^(1/(2*(m:ℝ)))) he (by positivity)
    (div_le_div_of_nonneg_right h1 (sqrt_nonneg _)) ?_ ?_ ?_
  · rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right h2 (sqrt_nonneg _)
  · rw [full_card _ _ (by omega)]
    exact le_of_lt hk
  · rw [div_pow,sq_sqrt (by positivity)]
    exact ha
#print axioms numeratorControlD
end
end TypicalBH
