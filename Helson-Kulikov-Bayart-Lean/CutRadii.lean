import Interior

noncomputable section
namespace Helson

def threshold (p r : ℝ) := (1-r^2)^p

theorem threshold_bounds {p r : ℝ} (hp : 1 < p) (hu : p ≤ 2) (hr : r^2 ≤ 1) :
    1-2*r^2 ≤ threshold p r ∧ threshold p r ≤ 1-r^2 := by
  have h0 := sub_nonneg.mpr hr
  have h1 : 1-r^2 ≤ 1 := sub_le_self _ (sq_nonneg _)
  refine ⟨?_, Real.rpow_le_self_of_le_one h0 h1 hp.le⟩
  have h := Real.rpow_le_rpow_of_exponent_ge' h0 h1 (zero_le_one.trans hp.le) hu
  rw [Real.rpow_two] at h
  exact le_trans (by nlinarith [sq_nonneg (r^2)]) h

theorem inner_slope {p r : ℝ} (hp : 1 < p) (hu : p ≤ 2) (hr : 0 < r) (hs : r ≤ 1/12)
    {z : ℂ} (hz : ‖z‖ ≤ r/2) :
    r^2/4 ≤ max (diskV p z - threshold p r) 0 * diskV p z := by
  have hr1 : r^2 ≤ 1 := by nlinarith
  have hz2 : ‖z‖^2 ≤ r^2/4 := by nlinarith [pow_le_pow_left₀ (norm_nonneg z) hz 2]
  have hv : 1-2*‖z‖^2 ≤ diskV p z :=
    (threshold_bounds hp hu (show ‖z‖^2 ≤ 1 by linarith)).1
  have hg : r^2/2 ≤ diskV p z - threshold p r := by
    linarith [(threshold_bounds hp hu hr1).2]
  calc
    _ = r^2/2 * (1/2) := by ring
    _ ≤ _ := mul_le_mul (hg.trans (le_max_left _ _)) (by linarith) (by norm_num) (le_max_right _ _)

theorem outer_gap {p r : ℝ} (hp : 1 < p) (hu : p ≤ 2) (hr : 0 < r) (hs : r ≤ 1/12)
    {z : ℂ} (hz : 3*r ≤ ‖z‖) (hb : ‖z‖ ≤ 1) :
    diskV p z + 7*r^2 ≤ threshold p r := by
  have hr1 : r^2 ≤ 1 := by nlinarith
  have hv : diskV p z ≤ 1-‖z‖^2 :=
    (threshold_bounds hp hu (show ‖z‖^2 ≤ 1 by nlinarith [norm_nonneg z])).2
  linarith [pow_le_pow_left₀ (by positivity : 0 ≤ 3*r) hz 2, (threshold_bounds hp hu hr1).1]

theorem tau_den {r : ℝ} (hr : 0 < r) (hs : r ≤ 1/12) {z : ℂ} (hz : ‖z‖ ≤ 3*r) :
    1/2 ≤ (1-‖z‖^2)^2 := by
  have h1 : (3*r)^2 ≤ (1/4 : ℝ)^2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 2
  have h2 := (pow_le_pow_left₀ (norm_nonneg z) hz 2).trans h1
  nlinarith [sq_nonneg (‖z‖^2)]

#print axioms threshold_bounds
#print axioms inner_slope
#print axioms outer_gap
#print axioms tau_den
end Helson
