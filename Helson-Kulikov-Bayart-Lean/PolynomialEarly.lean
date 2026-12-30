import KernelEarly
noncomputable section
namespace Helson
open MeasureTheory Real Set MvPolynomial
variable {n : ℕ} {p κ : ℝ}

theorem polynomial_early (hp : 1 < p) (hpk : p ≤ κ) (hu : κ ≤ 2)
    (P : MvPolynomial (Fin (n+1)) ℂ)
    (hn : ∫ y, polynomialDensity κ P y ∂bergmanLaw (n+1) p = 1) :
    let g := polynomialMarginal p κ P
    let L := marginalLoss p g
    let q := polynomialDensity κ P
    let G := polyVector hp (hp.trans_le hpk) P
    let d := (p-1)/10
    ∃ (w : Fin (n+1) → ℂ) (R : ℝ), ∃ hw : ∀ j, ‖w j‖ < 1, centeredAt p g w ∧
      1 ≤ R ∧ scale (radii w) (diskK w) (1/R) = (log R)^4 ∧
      ∀ H : ℝ, 0 ≤ H →
      let B := fun i => concreteKernel hp (hp.trans_le hpk) (hw i)
      let u := fun i => centerVector hp (hp.trans_le hpk) P i (w i)
      let hv := fun i => centerVector_small hp (hp.trans_le hpk) P hn i (hw i)
      let a := polyClock hp (hp.trans_le hpk) P w R H B u hv
      logPair p κ P ≤ 2*(orbitGain p q + log (2 + partMass p R q g w) +
        scaleLoss L + errorMass p R g w) + 64*log (320/(p-1)) +
        2*H + rotationError L + 2*exp (-1) +
        (2/κ)*(2*(1+d)*(projectionConstant p * L) + (1+d⁻¹)*(4*(∑ i, ∫ t in Ici a.start, a.remainderEnergy hp G i t) +
          12*((∑ i ∈ Finset.univ.filter (fun j => R < diskK w j), a.early i) + 24576*exp (-H)) +
          80*((1+310*stabilityConstant 1632)/(p-1))*L)) := by
  intro g L q G d
  obtain ⟨w,R,hw,hc,hr,he,ht⟩ := polynomial_projection hp hpk hu P hn
  refine ⟨w,R,hw,hc,hr,he,?_⟩
  intro H hH B u hv a
  have hd : 0 < d := div_pos (sub_pos.mpr hp) (by norm_num)
  have h := a.kernel_reduction hp hpk hu hw hr hH he (fun i => rfl)
  refine (ht H hH).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl)
      (show 0 ≤ 1+d⁻¹ by positivity))) (show 0 ≤ 2/κ by exact div_nonneg (by norm_num) (by linarith))))
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left h (by norm_num))

#print axioms polynomial_early
end Helson
