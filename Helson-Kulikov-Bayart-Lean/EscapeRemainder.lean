import RadialMean
import EscapeCost
noncomputable section
namespace Helson
open Real MeasureTheory MvPolynomial Set
variable {n : ℕ} {p R κ : ℝ} {g : Fin n → ℂ → ℝ} {w : Fin n → ℂ}

theorem error_split (hp : 1 < p) (hr : 1 ≤ R) (hw : ∀ j, ‖w j‖ < 1)
    (cg : ∀ j, Continuous (g j)) (hg : ∀ j z, 0 ≤ g j z)
    (he : scale (radii w) (diskK w) (1/R) = (log R)^4) :
    errorMass p R g w ≤ (∑ j, innerCost p (g j) (w j)) + 32 := by
  have hb := mul_le_mul_of_nonneg_left (rank_budget hw hr he) (by norm_num : (0:ℝ) ≤ 32)
  rw [mul_one,Finset.mul_sum] at hb
  apply le_trans _ (add_le_add le_rfl hb)
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j _
  have hm := escape_meas p (cg j).measurable (w j) 4
  have hi := cost_int hp (hw j) (cg j) (hg j) R (diskK w j)
  unfold costs
  rw [← integral_add_compl hm hi]
  apply add_le_add _ (outer_cost_bound hp (hw j) (cg j).measurable (hg j) R)
  apply le_of_eq
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem hm] with z hz
  simp only [testCost,if_pos hz]

def tailCost (p : ℝ) (f : ℂ → ℝ) :=
  ∫ z in {z | 4 < f z}, f z * max 0 (-log (f z * diskV p z)) ∂bergman p

theorem escape_remainder (hp : 1 < p) (hpk : p ≤ κ) (hu : κ ≤ 2)
    (P : MvPolynomial (Fin n) ℂ) (hn : ∫ y, polynomialDensity κ P y ∂bergmanLaw n p = 1) :
    let q := polynomialDensity κ P
    let g := polynomialMarginal p κ P
    let L := marginalLoss p g
    let μ := polyLaw p κ P
    ∃ (w : Fin n → ℂ) (R : ℝ), (∀ j, ‖w j‖ < 1) ∧ centeredAt p g w ∧
      1 ≤ R ∧ scale (radii w) (diskK w) (1/R) = (log R)^4 ∧
      (∫ y, escapeW p R g w y ∂μ) ≤ orbitGain p q + (34+log 81) +
        (1+6*stabilityConstant 1632)*L + ∑ j, tailCost p (recentered p (g j) (w j)) := by
  obtain ⟨w,R,hw,hc,hr,he,hf,hb⟩ := integrated_weight hp hpk hu P hn
  have hk := hp.trans_le hpk
  have cg := poly_marginal_cont hp hk P
  have ha := (radial_mass_bound hp hk P hn w).trans hf
  have hd := error_split hp hr hw cg (poly_marginal_nonneg p κ P) he
  have eq (j) : innerCost p (polynomialMarginal p κ P j) (w j) =
      tailCost p (recentered p (polynomialMarginal p κ P j) (w j)) :=
    inner_change hp (cg j).measurable (hw j)
  simp_rw [eq] at hd
  refine ⟨w,R,hw,hc,hr,he,hb.trans ?_⟩
  linarith only [ha,hd]

#print axioms error_split
#print axioms escape_remainder
end Helson
