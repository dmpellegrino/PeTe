import RosWeightedNearUpperMin
import Mathlib.Order.Interval.Finset.Fin
open Finset
namespace RosWeighted
noncomputable section
variable {n : ℕ}

theorem prefix_weight_bound (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hm : Antitone w) (k : Fin n) :
    (k.val : ℝ)*(w k)^2 ≤ ∑ i, (w i)^2 := by
  have h : ∑ i ∈ Iio k, (w k)^2 ≤ ∑ i ∈ Iio k, (w i)^2 := by
    apply sum_le_sum
    intro i hi
    exact pow_le_pow_left₀ (hw k) (hm (mem_Iio.mp hi).le) 2
  rw [sum_const,Fin.card_Iio,nsmul_eq_mul] at h
  exact h.trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => sq_nonneg _))

theorem geom_tail_weight (r : ℝ) (hr : 2 < r) (w : Fin n → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hm : Antitone w) (k : Fin n) :
    (∑ i, if k ≤ i then (w i)^(2*r/(r-1)) else 0)^(r-1) ≤
      (w k)^2*(∑ i, (w i)^2)^(r-1) := by
  let a := 2/(r-1)
  let S := ∑ i, (w i)^2
  have ha : 0 < a := div_pos (by norm_num) (by linarith)
  have hS : 0 ≤ S := sum_nonneg fun i _ => sq_nonneg _
  have htail : 0 ≤ ∑ i, if k ≤ i then (w i)^(2*r/(r-1)) else 0 := by
    apply sum_nonneg
    intro i hi
    split
    · exact Real.rpow_nonneg (hw i) _
    · exact le_rfl
  have hsum : (∑ i, if k ≤ i then (w i)^(2*r/(r-1)) else 0) ≤ (w k)^a*S := by
    rw [mul_sum]
    apply sum_le_sum
    intro i hi
    split
    · rename_i hki
      have hp := Real.rpow_le_rpow (hw i) (hm hki) ha.le
      have hp' : (w i)^(2*r/(r-1)) = (w i)^a*(w i)^2 := by
        rw [← Real.rpow_two, ← Real.rpow_add' (hw i) (by positivity : a+2 ≠ 0)]
        congr 1
        dsimp [a]
        field_simp [show r-1 ≠ 0 by linarith]
        <;> ring
      rw [hp']
      exact mul_le_mul_of_nonneg_right hp (sq_nonneg _)
    · exact mul_nonneg (Real.rpow_nonneg (hw k) _) (sq_nonneg _)
  have h := Real.rpow_le_rpow htail hsum (show 0 ≤ r-1 by linarith)
  rw [Real.mul_rpow (Real.rpow_nonneg (hw k) _) hS,← Real.rpow_mul (hw k),
      show a*(r-1)=2 by dsimp [a]; field_simp [show r-1 ≠ 0 by linarith], Real.rpow_two] at h
  exact h

theorem geom_tail_cutoff (r : ℝ) (hr : 2 < r) (w : Fin n → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hm : Antitone w) (k : Fin n) (hk : 0 < k.val) :
    (∑ i, if k ≤ i then (w i)^(2*r/(r-1)) else 0)^(r-1) ≤
      (∑ i, (w i)^2)^r/(k.val:ℝ) := by
  let S := ∑ i, (w i)^2
  have hS : 0 ≤ S := sum_nonneg fun _ _ => sq_nonneg _
  have hk' : 0 < (k.val:ℝ) := by exact_mod_cast hk
  have h := geom_tail_weight r hr w hw hm k
  have hpre := prefix_weight_bound w hw hm k
  have hwk : (w k)^2 ≤ S/(k.val:ℝ) := (le_div_iff₀ hk').2 (by simpa [mul_comm] using hpre)
  refine h.trans ((mul_le_mul_of_nonneg_right hwk (Real.rpow_nonneg hS _)).trans_eq ?_)
  rw [div_mul_eq_mul_div]
  congr 1
  change S * S^(r-1) = S^r
  by_cases hs0 : S = 0
  · rw [hs0,zero_mul,Real.zero_rpow (by linarith : r ≠ 0)]
  · rw [mul_comm,← Real.rpow_add_one hs0]
    congr 1
    ring
#print axioms prefix_weight_bound
#print axioms geom_tail_weight
#print axioms geom_tail_cutoff
end
end RosWeighted
