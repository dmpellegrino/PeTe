import EnergyTime
noncomputable section
namespace Helson
open MeasureTheory MvPolynomial Set Real
variable {n : ℕ} {p κ : ℝ}

theorem angular_multiplier (hp : 1 < p) (hpk : p ≤ κ) (hu : κ ≤ 2)
    (P : MvPolynomial (Fin n) ℂ) (hn : ∫ y, polynomialDensity κ P y ∂bergmanLaw n p = 1) :
    let g := polynomialMarginal p κ P
    let L := marginalLoss p g
    let K := stabilityConstant 1632
    ∃ (w : Fin n → ℂ) (R : ℝ), (∀ j, ‖w j‖ < 1) ∧ centeredAt p g w ∧
      1 ≤ R ∧ scale (radii w) (diskK w) (1/R) = (log R)^4 ∧
      (∑ j, ∫ z in escapeSet p (g j) (w j) 4, g j z ∂bergman p) ≤ (4*K)*L ∧
      √(cutoff R) * commonOverlap p (tensorDensity g) ≤ 80 * exp (2*K*L) ∧
      ∀ H : ℝ, 0 ≤ H →
        logPair p κ P ≤ (2/κ)*(∫ t in Ici (H+log (cutoff R)), energyTime p (mazurPoly κ P) t) +
          log (cutoff R) + 2*H + rotationError L + 2*exp (-1) := by
  obtain ⟨w,R,hw,hc,hr,he,hf,ho,ht⟩ := log_cut hp hpk hu P hn
  refine ⟨w,R,hw,hc,hr,he,hf,ho,?_⟩
  intro H hH
  apply (ht H hH).trans
  have h := small_energy hp (hp.trans_le hpk) hu P hn (H+log (cutoff R))
  exact add_le_add (add_le_add (add_le_add (add_le_add h le_rfl) le_rfl) le_rfl) le_rfl

#print axioms angular_multiplier
end Helson
