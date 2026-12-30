import PolynomialControl
noncomputable section
namespace Helson
open Real
variable {p L : ℝ}

theorem scale60 (hl : 0 ≤ L) :
    scaleLoss L ≤ 80 + (1+2*stabilityConstant 1632)*L := by
  let a := 2*stabilityConstant 1632*L
  have hs := stability_pos (by norm_num : (1:ℝ) ≤ 1632)
  have he := one_le_exp_iff.mpr (show 0 ≤ a by unfold a; positivity)
  have h := log_le_log (by positivity : 0 < 1+80*exp a)
    (show 1+80*exp a ≤ 81*exp a by linarith)
  rw [log_mul (by norm_num) (exp_pos _).ne',log_exp] at h
  unfold scaleLoss
  unfold a at h
  linarith only [h,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 81)]

theorem rotation60 (hl : 0 ≤ L) :
    rotationError L ≤ 5+32000*π*(L+2*stabilityConstant 1632*L+1) := by
  let t := 4*(L+2*stabilityConstant 1632*L+1)/((1/80)*(1/(20*π)))
  have hs := stability_pos (by norm_num : (1:ℝ) ≤ 1632)
  have ht : 0 ≤ t := by unfold t; positivity
  have h := (rpow_le_rpow ht (le_add_of_nonneg_left zero_le_one) (by norm_num : (0:ℝ) ≤ 1/4)).trans
    (rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right ht) (by norm_num : (1:ℝ)/4 ≤ 1))
  rw [rpow_one] at h
  change 5*t^((1:ℝ)/4) ≤ _
  refine (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 5)).trans_eq ?_
  unfold t
  field_simp [pi_pos.ne']
  ring

def scalarConst60 : ℝ := 100000*(1+π)*(1+stabilityConstant 1632)

theorem scalar60 (hp : 1 < p) (hu : p ≤ 2) (hl : 0 ≤ L)
    {I A B : ℝ} (ha : A ≤ 2 + (4*stabilityConstant 1632)*L)
    (hb : B ≤ (4*(1+270*stabilityConstant 1632)/(p-1)^2)*L+32) :
    2*(I+A+scaleLoss L+B)+64*log (320/(p-1))+2*(1-log (p-1))+
      rotationError L+2*exp (-1) ≤
      2*I + scalarConst60*(1-log (p-1)+L/(p-1)^2) := by
  have he := sub_pos.mpr hp
  have hu' : p-1 ≤ 1 := by linarith
  have hs := stability_pos (by norm_num : (1:ℝ) ≤ 1632)
  have hn := neg_nonneg.mpr (log_nonpos he.le hu')
  let x := L/(p-1)^2
  have hx : L ≤ x := le_div_self hl (by positivity) (pow_le_one₀ he.le hu')
  have h0 := hl.trans hx
  rw [div_mul_eq_mul_div, mul_div_assoc] at hb
  rw [log_div (by norm_num) he.ne']
  have h1 := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 320)
  have h2 := exp_le_one_iff.mpr (by norm_num : (-1:ℝ) ≤ 0)
  have h3 := scale60 hl
  have h4 := rotation60 hl
  let s := stabilityConstant 1632
  have h5 : 0 ≤ s := hs.le
  have h6 := sub_nonneg.mpr hx
  have h7 := pi_pos.le
  unfold scalarConst60
  dsimp only [s,x] at h0 h5 h6
  linarith only [ha,hb,h1,h2,h3,h4,hn,hs,h7,h0,h6,
    mul_nonneg h5 h6,mul_nonneg h7 h6,mul_nonneg h7 (mul_nonneg h5 h6),
    mul_nonneg h5 h0,mul_nonneg h7 h0,mul_nonneg h7 (mul_nonneg h5 h0),
    mul_nonneg h5 hn,mul_nonneg h7 hn,mul_nonneg h7 (mul_nonneg h5 hn),mul_nonneg h7 h5]

#print axioms scalar60
end Helson
