import OrbitReduction
noncomputable section
namespace Helson
open Real MeasureTheory
variable {n : ℕ} {p R : ℝ}

def radialTest (p g : ℝ) (z : ℂ) := (1-‖z‖^2)^(p-1)*g
def rankCoeff (K : ℝ) := ((1+log K)^4)⁻¹

theorem radial_test_bound {z : ℂ} {g h : ℝ} (hz : ‖z‖ < 1) (hg : 0 < g)
    (hh : radialTest p g z ≤ h) :
    radialDepth z ≤ log h - log (g*diskV p z) := by
  have ha : 0 < 1-‖z‖^2 := by nlinarith [norm_nonneg z]
  have ht : 0 < radialTest p g z := mul_pos (rpow_pos_of_pos ha _) hg
  have he := log_le_log ht hh
  unfold radialTest at he
  rw [log_mul (rpow_pos_of_pos ha _).ne' hg.ne',log_rpow ha] at he
  rw [radialDepth,max_eq_right (neg_nonneg.mpr (log_nonpos ha.le (by nlinarith [sq_nonneg ‖z‖]))),
    diskV,log_mul hg.ne' (rpow_pos_of_pos ha _).ne',log_rpow ha]
  linarith

theorem rank_test_bound {K v h : ℝ} (hk : 1 ≤ K) (hv : 0 < v) (hh : 1 ≤ h)
    (hc : rankCoeff K*v ≤ h) :
    clockRank (log K) ≤ log h + 4*(rankCoeff K*(K/v)^((1:ℝ)/4)) := by
  have hK := zero_lt_one.trans_le hk
  have ha := add_pos_of_pos_of_nonneg zero_lt_one (log_nonneg hk)
  have hs : 0 < rankCoeff K := by unfold rankCoeff; positivity
  have ht := log_le_log (mul_pos hs hv) hc
  have hl := log_le_sub_one_of_pos (mul_pos hs (rpow_pos_of_pos (div_pos hK hv) ((1:ℝ)/4)))
  rw [log_mul hs.ne' hv.ne'] at ht
  rw [log_mul hs.ne' (rpow_pos_of_pos (div_pos hK hv) _).ne',
    log_rpow (div_pos hK hv),log_div hK.ne' hv.ne'] at hl
  have he : log (rankCoeff K) = -4*log (1+log K) := by
    rw [rankCoeff,log_inv,log_pow]; norm_num
  apply max_le
  · exact add_nonneg (log_nonneg hh) (by positivity)
  · linarith

#print axioms radial_test_bound
#print axioms rank_test_bound
open scoped Classical

theorem coordinate_test_bound {g : Fin n → ℂ → ℝ} {w y : Fin n → ℂ}
    {v : Fin n → ℝ} {h : ℝ} (hr : 1 ≤ R) (hh : 1 ≤ h)
    (hy : ∀ j, ‖y j‖ < 1)
    (he : ∀ j, y j ∈ escapeSet p (g j) (w j) 4 →
      0 < g j (y j) ∧ radialTest p (g j (y j)) (y j) ≤ h)
    (hk : ∀ j, R < diskK w j → 0 < v j ∧ rankCoeff (diskK w j)*v j ≤ h) :
    let D := fun j => if y j ∈ escapeSet p (g j) (w j) 4 then
        max 0 (-log (g j (y j)*diskV p (y j)))
      else if R < diskK w j then 4*(rankCoeff (diskK w j)*(diskK w j/v j)^((1:ℝ)/4)) else 0
    escapeW p R g w y ≤ max (log (cutoff R)/2) (log h) + ∑ j, D j := by
  intro D
  have hd (j) : 0 ≤ D j := by
    unfold D
    split
    · exact le_max_left _ _
    split
    · rename_i hj
      have ha := hr.trans hj.le
      have hp := zero_lt_one.trans_le ha
      have hv := (hk j hj).1
      have hl := log_nonneg ha
      unfold rankCoeff
      positivity
    · exact le_rfl
  have hs (j) : D j ≤ ∑ i, D i :=
    Finset.single_le_sum (fun i _ => hd i) (Finset.mem_univ j)
  apply escapeW_majorant (log_nonneg hh) (Finset.sum_nonneg fun i _ => hd i)
  · intro j hj
    have h1 := radial_test_bound (hy j) (he j hj).1 (he j hj).2
    have h2 := hs j
    simp only [D,if_pos hj] at h2
    rw [sub_eq_add_neg] at h1
    exact h1.trans (add_le_add le_rfl ((le_max_right _ _).trans h2))
  · intro j hj hj'
    have h2 := hs j
    simp only [D,if_neg hj,if_pos hj'] at h2
    exact (rank_test_bound (hr.trans hj'.le) (hk j hj').1 hh (hk j hj').2).trans
      (add_le_add le_rfl h2)

#print axioms coordinate_test_bound
end Helson
