import ProjectionBound
noncomputable section
namespace Helson
open MeasureTheory Real Set MvPolynomial
variable {n : ℕ} {p κ : ℝ}

theorem polynomial_projection (hp : 1 < p) (hpk : p ≤ κ) (hu : κ ≤ 2)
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
        (2/κ)*(2*(1+d)*(projectionConstant p * L) + (1+d⁻¹)*((∑ i, (4*(∫ t in Ici a.start, a.remainderEnergy hp G i t) +
          12*(∫ t in Ici a.start, a.kernelEnergy i t))) +
          80*((1+310*stabilityConstant 1632)/(p-1))*L)) := by
  intro g L q G d
  obtain ⟨w,R,hw,hc,hr,he,ht⟩ := polynomial_concrete hp hpk hu P hn
  refine ⟨w,R,hw,hc,hr,he,?_⟩
  intro H hH B u hv a
  have hd : 0 < d := div_pos (sub_pos.mpr hp) (by norm_num)
  have hl : a.weightedLoss hp G ≤ projectionConstant p * L :=
    projection_bound hp hpk hu P hn hw R H hc
  exact (ht H hH).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left hl (show 0 ≤ 2*(1+d) by positivity)) le_rfl)
    (show 0 ≤ 2/κ by exact div_nonneg (by norm_num) (by linarith))))

#print axioms polynomial_projection

theorem integrated_projection_error (hp : 1 < p) (hpk : p ≤ κ) (hu : κ ≤ 2)
    (P : MvPolynomial (Fin (n+1)) ℂ) (hn : ∫ y, polynomialDensity κ P y ∂bergmanLaw (n+1) p = 1)
    {w : Fin (n+1) → ℂ} (hw : ∀ i, ‖w i‖ < 1) (R H : ℝ)
    (hc : centeredAt p (polynomialMarginal p κ P) w) :
    let hk := hp.trans_le hpk
    let a := paperClock hp hk P hn hw R H
    let G := polyVector hp hk P
    (∑ i, ∫ t in Ici a.start, 2*a.loss hp G i t) ≤
      2*projectionConstant p*marginalLoss p (polynomialMarginal p κ P) := by
  intro hk a G
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (projection_bound hp hpk hu P hn hw R H hc)
    (by norm_num : (0:ℝ) ≤ 2))
  change _ ≤ 2*a.weightedLoss hp G
  unfold ClockData.weightedLoss
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  obtain ⟨C,hG⟩ := vector_bdd hp hk P
  obtain ⟨M,hm⟩ := kernel_density_bdd hp (hw i) (concrete_kernel_density hp hk (hw i))
  have hi := a.residual_moment hp G i (hw i) hG hm
  have hi' := (a.window_bound hp hw G i hi).1
  rw [integral_const_mul,(a.loss_integral hp G i hi').2]

#print axioms integrated_projection_error
end Helson
