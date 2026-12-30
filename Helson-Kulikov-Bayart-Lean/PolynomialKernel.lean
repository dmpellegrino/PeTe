import KernelUniform
noncomputable section
namespace Helson
open MeasureTheory Real Set MvPolynomial
variable {n : ℕ} {p κ : ℝ}

theorem polynomial_kernel (hp : 1 < p) (hpk : p ≤ κ) (hu : κ ≤ 2)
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
          12*(kernelConstant*exp (-H)) +
          80*((1+310*stabilityConstant 1632)/(p-1))*L)) := by
  intro g L q G d
  obtain ⟨w,R,hw,hc,hr,he,ht⟩ := polynomial_projection hp hpk hu P hn
  refine ⟨w,R,hw,hc,hr,he,?_⟩
  intro H hH B u hv a
  have hd : 0 < d := div_pos (sub_pos.mpr hp) (by norm_num)
  have h := a.kernel_uniform hp hpk hu hw hr hH (fun i => rfl) he
  refine (ht H hH).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl)
      (show 0 ≤ 1+d⁻¹ by positivity))) (show 0 ≤ 2/κ by exact div_nonneg (by norm_num) (by linarith))))
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left h (by norm_num))

#print axioms polynomial_kernel
theorem polynomial_remaining (hp : 1 < p) (hpk : p ≤ κ) (hu : κ ≤ 2)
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
      logPair p κ P ≤ 2*(orbitGain p q + log (2 + partMass p R q g w) +
        scaleLoss L + errorMass p R g w) + 64*log (320/(p-1)) +
        2*H + rotationError L + 2*exp (-1) +
        (2/κ)*(2*(1+d)*(projectionConstant p * L) + (1+d⁻¹)*(4*(∑ i, ∫ t in Ici a.start, a.remainderEnergy hp G i t) +
          12*(kernelConstant*(exp (-1)*(p-1))) +
          80*((1+310*stabilityConstant 1632)/(p-1))*L)) := by
  intro g L q G d
  obtain ⟨w,R,hw,hc,hr,he,ht⟩ := polynomial_kernel hp hpk hu P hn
  refine ⟨w,R,hw,hc,hr,he,?_⟩
  intro H B u hv a
  have heps := sub_pos.mpr hp
  have hH : 0 ≤ H := by
    unfold H
    linarith [log_nonpos heps.le (show p-1 ≤ 1 by linarith)]
  have heq : exp (-H) = exp (-1)*(p-1) := by
    rw [show -H = -1+log (p-1) by unfold H; ring,exp_add,exp_log heps]
  rw [← heq]
  exact ht H hH

#print axioms polynomial_remaining
end Helson
