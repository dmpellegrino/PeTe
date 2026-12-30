import KernelEscape
import RemainderTime
import KernelTime
import RadialTime
noncomputable section
namespace Helson
open MeasureTheory Real Set MvPolynomial
variable {n : ℕ} {p κ : ℝ}

theorem polynomial_two_energies (hp : 1 < p) (hpk : p ≤ κ) (hu : κ ≤ 2)
    (P : MvPolynomial (Fin (n+1)) ℂ)
    (hn : ∫ y, polynomialDensity κ P y ∂bergmanLaw (n+1) p = 1) :
    let g := polynomialMarginal p κ P
    let L := marginalLoss p g
    let q := polynomialDensity κ P
    let G := polyVector hp (hp.trans_le hpk) P
    let d := (p-1)/10
    ∃ (w : Fin (n+1) → ℂ) (R : ℝ), (∀ j, ‖w j‖ < 1) ∧ centeredAt p g w ∧
      1 ≤ R ∧ scale (radii w) (diskK w) (1/R) = (log R)^4 ∧
      ∀ H : ℝ, 0 ≤ H → ∀ (B : Fin (n+1) → OneDisk p)
        (u : Fin (n+1) → DiskHilbert n p) (hv : ∀ i, ‖u i‖ ≤ 1),
      let a := polyClock hp (hp.trans_le hpk) P w R H B u hv
      (∀ i, ∀ᵐ z ∂bergman p, ‖B i z‖^2 = jac (-w i) z ^ p) →
      (∀ i, ∃ C : ℝ, 0 ≤ C ∧ ∀ θ, oneGap (B i) θ ≤ 2*C*(1-cos θ)) →
      logPair p κ P ≤ 2*(orbitGain p q + log (2 + partMass p R q g w) +
        scaleLoss L + errorMass p R g w) + 64*log (320/(p-1)) +
        2*H + rotationError L + 2*exp (-1) +
        (2/κ)*(2*(1+d)*a.weightedLoss hp G + (1+d⁻¹)*((∑ i, (4*(∫ t in Ici a.start, a.remainderEnergy hp G i t) +
          12*(∫ t in Ici a.start, a.kernelEnergy i t))) +
          80*((1+310*stabilityConstant 1632)/(p-1))*L)) := by
  intro g L q G d
  obtain ⟨w,R,hw,hc,hr,he,ht⟩ := polynomial_bounded_kernels hp hpk hu P hn
  refine ⟨w,R,hw,hc,hr,he,?_⟩
  intro H hH B u hv a hB hi
  have hk (i) : IntegrableOn (a.kernelEnergy i) (Ici a.start) := by
    obtain ⟨C,hC,hm⟩ := hi i
    exact a.kernel_integrable hp i (one_time_integrated hp (B i) hC hm a.start).1
  have hg : IntegrableOn (energyTime p G) (Ici a.start) := by
    unfold G
    rw [vector_energy]
    exact energy_time_integrable hp (hp.trans_le hpk) hu P hn _
  have hj (i) := a.remainder_integrable hp G i hg (hk i)
  have h := ht H hH B u hv (fun i => kernel_density_bdd hp (hw i) (hB i)) hj hk
  refine h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ ?_)) ?_))
  · change a.threeCosts hp G ≤ _
    unfold ClockData.threeCosts
    rw [Finset.sum_add_distrib]
    apply add_le_add le_rfl
    unfold L marginalLoss
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [a.bad_change hp i (hw i) (hB i),mul_assoc]
    exact mul_le_mul_of_nonneg_left (marginal_escape_depth hp hpk hu P hn i (hw i) (hc i)) (by norm_num)
  · change 0 ≤ 1 + d⁻¹
    have hd : 0 < d := div_pos (sub_pos.mpr hp) (by norm_num)
    positivity
  · exact div_nonneg (by norm_num) (by linarith)

#print axioms polynomial_two_energies
end Helson
