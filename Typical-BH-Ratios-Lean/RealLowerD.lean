import Ratios
namespace TypicalBH
open Real Finset

theorem realLowerD {ι : Type} [Fintype ι] [Nonempty ι] {m : ℕ} (hm : 0 < m) (a : ι → ℝ) :
    let q := 2*(m:ℝ)/(m+1)
    √(∑ i, (a i)^2) ≤ (∑ i, |a i|^q)^(1/q) := by
  intro q
  have hq : 0 < q := by unfold q; positivity
  have hq2 : q ≤ 2 := by unfold q; rw [div_le_iff₀ (by positivity)]; linarith
  have hr : 0 ≤ 2/q-1 := sub_nonneg.mpr ((le_div_iff₀ hq).mpr (by linarith))
  let S := ∑ i, |a i|^q
  have hs : 0 ≤ S := by unfold S; positivity
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  change _ ≤ (S ^ (1/q))^2
  calc
    _ ≤ ∑ i, |a i|^q * S^(2/q-1) := by
      apply sum_le_sum
      intro i hi
      have hle : |a i|^q ≤ S := single_le_sum (f := fun j => |a j|^q)
        (fun j _ => by positivity) hi
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (rpow_le_rpow (by positivity) hle hr)
        (by positivity : 0 ≤ |a i|^q))
      rw [← rpow_mul (abs_nonneg _), ← rpow_add_of_nonneg (abs_nonneg _) hq.le
        (mul_nonneg hq.le hr), show q + q*(2/q-1) = 2 by field_simp; ring, rpow_two, sq_abs]
    _ = _ := by
      rw [← sum_mul]
      change S * S^(2/q-1) = _
      calc
        _ = S^(1:ℝ) * S^(2/q-1) := by rw [rpow_one]
        _ = _ := by
          rw [← rpow_add_of_nonneg hs zero_le_one hr, ← rpow_two (S ^ (1/q)),
            ← rpow_mul hs, show 1+(2/q-1)=1/q*2 by ring]
#print axioms realLowerD
end TypicalBH
