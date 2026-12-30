import LocalSlice
noncomputable section
namespace Helson
open MeasureTheory Real MvPolynomial
variable {n : ℕ} {p κ : ℝ}

theorem polynomial_rotation_reduction (hp : 1 < p) (hpk : p ≤ κ) (hu : κ ≤ 2)
    (P : MvPolynomial (Fin (n+1)) ℂ)
    (hn : ∫ y, polynomialDensity κ P y ∂bergmanLaw (n+1) p = 1) :
    let g := polynomialMarginal p κ P
    let L := marginalLoss p g
    let q := polynomialDensity κ P
    let G := polyVector hp (hp.trans_le hpk) P
    let d := (p-1)/10
    ∃ (w : Fin (n+1) → ℂ) (R : ℝ), ∃ hw : ∀ j, ‖w j‖ < 1, centeredAt p g w ∧
      1 ≤ R ∧ scale (radii w) (diskK w) (1/R) = (log R)^4 ∧
      let H := 1-log (p-1)
      let B := fun i => concreteKernel hp (hp.trans_le hpk) (hw i)
      let u := fun i => centerVector hp (hp.trans_le hpk) P i (w i)
      let hv := fun i => centerVector_small hp (hp.trans_le hpk) P hn i (hw i)
      let a := polyClock hp (hp.trans_le hpk) P w R H B u hv
      ∀ C : ℝ, 0 ≤ C → a.rotationControl hp G κ C →
      logPair p κ P ≤ 2*(orbitGain p q + log (2 + partMass p R q g w) +
        scaleLoss L + errorMass p R g w) + 64*log (320/(p-1)) +
        2*H + rotationError L + 2*exp (-1) +
        (2/κ)*(2*(1+d)*(projectionConstant p * L) + (1+d⁻¹)*(4*(200000*C*stabilityConstant 1632*L/(p-1)) +
          12*(kernelConstant*(exp (-1)*(p-1))) +
          80*((1+310*stabilityConstant 1632)/(p-1))*L)) := by
  intro g L q G d
  obtain ⟨w,R,hw,hc,hr,he,ht⟩ := polynomial_remaining hp hpk hu P hn
  refine ⟨w,R,hw,hc,hr,he,?_⟩
  intro H B u hv a C hC hg
  have hd : 0 < d := div_pos (sub_pos.mpr hp) (by norm_num)
  have h := concrete_fractional_sum hp hpk hu P hn hw hr hc C hC hg
  refine ht.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add (add_le_add ?_ le_rfl) le_rfl)
      (show 0 ≤ 1+d⁻¹ by positivity))) (show 0 ≤ 2/κ by exact div_nonneg (by norm_num) (by linarith))))
  exact mul_le_mul_of_nonneg_left h (by norm_num)

#print axioms polynomial_rotation_reduction
end Helson
