import EscapeKL
noncomputable section
namespace Helson
open MeasureTheory Real MvPolynomial Set
variable {n : ℕ} {p κ R : ℝ} {w : Fin n → ℂ}

theorem rejectionKL (hp : 1 < p) (hpk : p ≤ κ) (hu : κ ≤ 2)
    (P : MvPolynomial (Fin n) ℂ) (hn : ∫ y, polynomialDensity κ P y ∂bergmanLaw n p = 1)
    (hw : ∀ j, ‖w j‖ < 1) (hc : centeredAt p (polynomialMarginal p κ P) w)
    (hr : 1 ≤ R) (he : scale (radii w) (diskK w) (1/R) = (log R)^4) (H : ℝ) :
    let q := polynomialDensity κ P
    let g := polynomialMarginal p κ P
    let μ := polyLaw p κ P
    let mass := fun t => μ.real {y : Fin n → ℂ |
      (∏ j, acceptCoord p R H (p-1) (g j) (w j) (diskK w j) t (y j)) = 0}
    let T := H+log (cutoff R)
    IntegrableOn mass (Ici T) ∧
    (2/κ)*((1+(p-1)/10)*(∫ t in Ici T, mass t))+log (cutoff R) ≤
      2*(orbitGain p q + escapeConstant*(1+marginalLoss p g/(p-1)^2)) +
        64*log (320/(p-1)) := by
  obtain ⟨_,hi,hb⟩ := rejected_product_bound hp hpk hu P hn hw hr H
  exact ⟨hi,hb.trans (add_le_add (mul_le_mul_of_nonneg_left
    (escapeKL hp hpk hu P hn hw hc hr he) (by norm_num)) le_rfl)⟩

theorem escapeConstant_pos : 0 < escapeConstant := by
  have h := stability_pos (by norm_num : (1:ℝ) ≤ 1632)
  unfold escapeConstant
  positivity

#print axioms rejectionKL
end Helson
