import EscapeMask
import EscapeMass
noncomputable section
namespace Helson
open MeasureTheory MvPolynomial Real Set
variable {n : ℕ} {p κ R : ℝ}

theorem rank_formula {K : ℝ} (h : 1 ≤ K) :
    clockRank (log K) = max 0 (log (K*((1+log K)^(-4:ℤ))^5)) := by
  have hp := zero_lt_one.trans_le h
  have hl := log_nonneg h
  rw [clockRank,log_mul hp.ne' (by positivity),log_pow,log_zpow]
  norm_num
  ring_nf

theorem depth_formula {z : ℂ} (hz : ‖z‖ < 1) :
    radialDepth z = -log (1-‖z‖^2) := by
  exact max_eq_right (neg_nonneg.mpr (log_nonpos
    (by nlinarith [norm_nonneg z]) (by linarith [sq_nonneg ‖z‖])))

theorem rejected_product_bound (hp : 1 < p) (hpk : p ≤ κ) (hu : κ ≤ 2)
    (P : MvPolynomial (Fin n) ℂ) (hn : ∫ y, polynomialDensity κ P y ∂bergmanLaw n p = 1)
    {w : Fin n → ℂ} (hw : ∀ j, ‖w j‖ < 1) (hr : 1 ≤ R) (H : ℝ) :
    let μ := polyLaw p κ P
    let g := polynomialMarginal p κ P
    let mass := fun t => μ.real {y : Fin n → ℂ |
      (∏ j, acceptCoord p R H (p-1) (g j) (w j) (diskK w j) t (y j)) = 0}
    let T := H+log (cutoff R)
    Integrable (escapeW p R g w) μ ∧ IntegrableOn mass (Ici T) ∧
    (2/κ)*((1+(p-1)/10)*(∫ t in Ici T, mass t))+log (cutoff R) ≤
      2*(∫ y, escapeW p R g w y ∂μ)+64*log (320/(p-1)) := by
  dsimp only
  simp_rw [rejection_product]
  exact rejection_bound hp (sub_pos.mpr hp) (by linarith) (by linarith) P hn hw hr H

#print axioms rank_formula
#print axioms depth_formula
#print axioms rejected_product_bound
end Helson
