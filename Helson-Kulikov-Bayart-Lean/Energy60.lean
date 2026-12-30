import PolynomialControl
noncomputable section
namespace Helson
open Real

def energyConst60 : ℝ :=
  let S := stabilityConstant 1632
  2*(4*(5*(4*(1+270*S) + log 4*(10*S))) +
    11*(4*200000*rotationConstant*S + 12*kernelConstant*exp (-1) + 80*(1+310*S)))

theorem energyConst60_pos : 0 < energyConst60 := by
  have hs : 0 < stabilityConstant 1632 := stability_pos (by norm_num)
  have hl := Real.log_pos (by norm_num : (1:ℝ) < 4)
  have he := envelopeConstant_pos
  unfold energyConst60 kernelConstant earlyConstant rotationConstant
  dsimp only
  positivity

theorem energy60 {p κ L : ℝ} (hp : 1 < p) (hk : p ≤ κ) (hu : κ ≤ 2) (hl : 0 ≤ L) :
    let d := (p-1)/10
    let C := rotationConstant
    (2/κ)*(2*(1+d)*(projectionConstant p * L) + (1+d⁻¹)*(4*(200000*C*stabilityConstant 1632*L/(p-1)) +
          12*(kernelConstant*(exp (-1)*(p-1))) +
          80*((1+310*stabilityConstant 1632)/(p-1))*L)) ≤ energyConst60 * (1+L/(p-1)^2) := by
  intro d C
  let S := stabilityConstant 1632
  let A := 5*(4*(1+270*S) + log 4*(10*S))
  let B := 4*200000*C*S + 80*(1+310*S)
  let D := 12*kernelConstant*exp (-1)
  let t := p-1
  have ht : 0 < t := sub_pos.mpr hp
  have ht1 : t ≤ 1 := by unfold t; linarith
  have hs : 0 < S := stability_pos (by norm_num)
  have hC : 0 < C := by unfold C rotationConstant; positivity
  have hK : 0 < kernelConstant := by
    have he := envelopeConstant_pos
    unfold kernelConstant earlyConstant
    positivity
  have hg := Real.log_pos (by norm_num : (1:ℝ) < 4)
  have ha : 0 < A := by unfold A; positivity
  have hB : 0 < B := by unfold B; positivity
  have hD : 0 < D := by unfold D; positivity
  have hd : 0 < d := div_pos ht (by norm_num)
  have h1 : 2*(1+d) ≤ 4 := by unfold d; linarith
  have h2 : 1+d⁻¹ ≤ 11/t := by
    change 1+(t/10)⁻¹ ≤ 11/t
    rw [inv_div]
    rw [← mul_div_cancel_right₀ (1:ℝ) ht.ne',← add_div]
    exact div_le_div_of_nonneg_right (by linarith) ht.le
  have h3 : projectionConstant p ≤ A/t^2 := by
    change 5*(4*(1+270*S)/t^2 + log 4*(10*S/t)) ≤ _
    have h : 10*S/t ≤ 10*S/t^2 := div_le_div_of_nonneg_left (by positivity)
      (by positivity) (by nlinarith)
    refine le_trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left h hg.le)) (by norm_num : (0:ℝ) ≤ 5)) ?_
    unfold A
    exact le_of_eq (by ring)
  have he : 4*(200000*C*stabilityConstant 1632*L/(p-1)) +
          12*(kernelConstant*(exp (-1)*(p-1))) +
          80*((1+310*stabilityConstant 1632)/(p-1))*L = B*L/t + D*t := by
    unfold B D S t
    ring
  rw [he]
  have hproj : 0 ≤ projectionConstant p := by
    change 0 ≤ 5*(4*(1+270*S)/t^2 + log 4*(10*S/t))
    positivity
  have h4 : 2/κ ≤ 2 := div_le_self (by norm_num) (hp.le.trans hk)
  have hκ : 0 < κ := by linarith
  refine le_trans (b := 2*(4*(A/t^2*L) + 11/t*(B*L/t+D*t))) ?_ ?_
  · gcongr
  change _ ≤ 2*(4*A+11*(4*200000*C*S+D+80*(1+310*S)))*(1+L/t^2)
  have hh : 4*200000*C*S+D+80*(1+310*S) = B+D := by unfold B; ring
  rw [hh]
  have heq : 2*(4*(A/t^2*L) + 11/t*(B*L/t+D*t)) =
      2*((4*A+11*B)*(L/t^2)+11*D) := by field_simp; ring
  rw [heq]
  refine le_trans (le_add_of_nonneg_right (show 0 ≤ 2*(4*A+11*B+11*D*(L/t^2)) by positivity)) ?_
  exact le_of_eq (by ring)

#print axioms energy60
#print axioms energyConst60_pos
end Helson
