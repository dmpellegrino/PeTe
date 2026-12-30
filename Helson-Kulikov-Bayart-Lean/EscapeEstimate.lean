import TestMass
noncomputable section
namespace Helson
open Real MeasureTheory MvPolynomial Set
variable {n : ℕ} {p κ : ℝ}

theorem scale_loss_linear {L : ℝ} (h : 0 ≤ 4*stabilityConstant 1632*L) :
    scaleLoss L ≤ log 81 + (1+2*stabilityConstant 1632)*L := by
  have ha : 0 ≤ 2*stabilityConstant 1632*L := by linarith
  have he := one_le_exp_iff.mpr ha
  have hl := log_le_log (by positivity : 0 < 1+80*exp (2*stabilityConstant 1632*L))
    (by linarith : 1+80*exp (2*stabilityConstant 1632*L) ≤ 81*exp (2*stabilityConstant 1632*L))
  rw [log_mul (by norm_num) (exp_pos _).ne',log_exp] at hl
  unfold scaleLoss
  linarith

theorem integrated_weight (hp : 1 < p) (hpk : p ≤ κ) (hu : κ ≤ 2)
    (P : MvPolynomial (Fin n) ℂ) (hn : ∫ y, polynomialDensity κ P y ∂bergmanLaw n p = 1) :
    let q := polynomialDensity κ P
    let g := polynomialMarginal p κ P
    let L := marginalLoss p g
    let μ := polyLaw p κ P
    ∃ (w : Fin n → ℂ) (R : ℝ), (∀ j, ‖w j‖ < 1) ∧ centeredAt p g w ∧
      1 ≤ R ∧ scale (radii w) (diskK w) (1/R) = (log R)^4 ∧
      (∑ j, ∫ z in escapeSet p (g j) (w j) 4, g j z ∂bergman p) ≤ (4*stabilityConstant 1632)*L ∧
      (∫ y, escapeW p R g w y ∂μ) ≤ orbitGain p q + (2+log 81) +
        (1+2*stabilityConstant 1632)*L + radialMass p q g w + errorMass p R g w := by
  obtain ⟨w,R,hw,hc,hr,he,hf,hb,_⟩ := integrated_rejection hp hpk hu P hn
  have hk := hp.trans_le hpk
  have hg := poly_marginal_nonneg p κ P
  have h0 := (Finset.sum_nonneg (fun j _ => integral_nonneg (μ :=
    (bergman p).restrict (escapeSet p (polynomialMarginal p κ P j) (w j) 4)) (hg j))).trans hf
  have h1 := scale_loss_linear h0
  have ha := part_bound hp hr hw (polynomial_cont hk P) (polynomial_nonneg κ P) hn
    (poly_marginal_cont hp hk P) hg he
  have hpos : 0 ≤ partMass p R (polynomialDensity κ P) (polynomialMarginal p κ P) w :=
    Finset.sum_nonneg fun j _ => integral_nonneg fun z => mul_nonneg
      (integral_nonneg fun _ => orbit_nonneg (polynomial_nonneg κ P) _) (part_pos _ _ _ _ _ _)
  have hl := log_le_sub_one_of_pos (add_pos_of_pos_of_nonneg (by norm_num : (0:ℝ) < 2) hpos)
  refine ⟨w,R,hw,hc,hr,he,hf,hb.trans ?_⟩
  linarith only [ha,h1,hl]

#print axioms integrated_weight
end Helson
