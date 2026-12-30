import AverageControl
import LocalResidual
import LargeAngle
noncomputable section
namespace Helson
open MeasureTheory Real MvPolynomial Set
variable {n : ℕ} {p κ : ℝ}

theorem polynomial_control (hp : 1 < p) (hk : p ≤ κ) (hu : κ ≤ 2)
    (P : MvPolynomial (Fin (n+1)) ℂ)
    (hn : ∫ y, polynomialDensity κ P y ∂bergmanLaw (n+1) p = 1)
    {w : Fin (n+1) → ℂ} (hw : ∀ i, ‖w i‖ < 1) (R H : ℝ) :
    (paperClock hp (hp.trans_le hk) P hn hw R H).rotationControl hp
      (polyVector hp (hp.trans_le hk) P) κ rotationConstant := by
  apply rotation_split hp (hp.trans_le hk) P hn hw R H
  intro i X hX θ y Z
  let a := paperClock hp (hp.trans_le hk) P hn hw R H
  have cu := rawZ_cont (p := p) (hp.trans_le hk) P i (hw i) y
  by_cases ht : exp X*‖(1:ℂ)-Complex.exp (θ*Complex.I)‖ < 1/32
  · refine average_control hp (hk.trans hu) cu (a.inner_meas (clock H X))
      (fun _ hz => a.inner_depth hX hz) ?_
    intro z hz h
    exact local_residual hp hk hu P i (hw i) y h (a.inner_depth hX hz) θ ht
  refine (large_angle hp hk hu ht (disk_cont_integrable hp cu) (a.innerSet (clock H X))).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (show (4096:ℝ) ≤ rotationConstant by unfold rotationConstant; exact le_add_of_nonneg_left (by positivity))
    (by unfold fracGap; positivity)) (integral_nonneg fun _ => sq_nonneg _)

#print axioms polynomial_control



theorem polynomial_energy_bound (hp : 1 < p) (hpk : p ≤ κ) (hu : κ ≤ 2)
    (P : MvPolynomial (Fin (n+1)) ℂ)
    (hn : ∫ y, polynomialDensity κ P y ∂bergmanLaw (n+1) p = 1) :
    let g := polynomialMarginal p κ P
    let L := marginalLoss p g
    let q := polynomialDensity κ P
    let d := (p-1)/10
    ∃ (w : Fin (n+1) → ℂ) (R : ℝ), ∃ _hw : ∀ j, ‖w j‖ < 1, centeredAt p g w ∧
      1 ≤ R ∧ scale (radii w) (diskK w) (1/R) = (log R)^4 ∧
      let H := 1-log (p-1)
      let C := rotationConstant
      logPair p κ P ≤ 2*(orbitGain p q + log (2 + partMass p R q g w) +
        scaleLoss L + errorMass p R g w) + 64*log (320/(p-1)) +
        2*H + rotationError L + 2*exp (-1) +
        (2/κ)*(2*(1+d)*(projectionConstant p * L) + (1+d⁻¹)*(4*(200000*C*stabilityConstant 1632*L/(p-1)) +
          12*(kernelConstant*(exp (-1)*(p-1))) +
          80*((1+310*stabilityConstant 1632)/(p-1))*L)) := by
  intro g L q d
  obtain ⟨w,R,hw,hc,hr,he,ht⟩ := polynomial_remaining hp hpk hu P hn
  refine ⟨w,R,hw,hc,hr,he,?_⟩
  intro H C
  have hC : 0 ≤ C := by unfold C rotationConstant; positivity
  have hg := polynomial_control hp hpk hu P hn hw R H
  have hd : 0 < d := div_pos (sub_pos.mpr hp) (by norm_num)
  have h := concrete_fractional_sum hp hpk hu P hn hw hr hc C hC hg
  refine ht.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add (add_le_add ?_ le_rfl) le_rfl)
      (show 0 ≤ 1+d⁻¹ by positivity))) (show 0 ≤ 2/κ by exact div_nonneg (by norm_num) (by linarith))))
  exact mul_le_mul_of_nonneg_left h (by norm_num)

#print axioms polynomial_energy_bound
theorem polynomial_remainder_bound (hp : 1 < p) (hpk : p ≤ κ) (hu : κ ≤ 2)
    (P : MvPolynomial (Fin (n+1)) ℂ) (hn : ∫ y, polynomialDensity κ P y ∂bergmanLaw (n+1) p = 1)
    {w : Fin (n+1) → ℂ} (hw : ∀ i, ‖w i‖ < 1) {R : ℝ} (hr : 1 ≤ R)
    (hc : centeredAt p (polynomialMarginal p κ P) w) :
    let hk := hp.trans_le hpk
    let a := paperClock hp hk P hn hw R (1-log (p-1))
    let G := polyVector hp hk P
    let C := rotationConstant
    (∑ i, ∫ t in Ici a.start, a.remainderEnergy hp G i t) ≤
      200000*C*stabilityConstant 1632*marginalLoss p (polynomialMarginal p κ P)/(p-1) := by
  exact concrete_fractional_sum hp hpk hu P hn hw hr hc rotationConstant
    (by unfold rotationConstant; positivity) (polynomial_control hp hpk hu P hn hw R _)

#print axioms polynomial_remainder_bound
end Helson
