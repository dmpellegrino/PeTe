import ConcreteKernel
import ConcreteRegular
import ConcreteSlice
import SliceRemainder
noncomputable section
namespace Helson
open MeasureTheory Real Set MvPolynomial
variable {n : ℕ} {p κ : ℝ}

theorem polynomial_concrete (hp : 1 < p) (hpk : p ≤ κ) (hu : κ ≤ 2)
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
        (2/κ)*(2*(1+d)*a.weightedLoss hp G + (1+d⁻¹)*((∑ i, (4*(∫ t in Ici a.start, a.remainderEnergy hp G i t) +
          12*(∫ t in Ici a.start, a.kernelEnergy i t))) +
          80*((1+310*stabilityConstant 1632)/(p-1))*L)) := by
  intro g L q G d
  obtain ⟨w,R,hw,hc,hr,he,ht⟩ := polynomial_two_energies hp hpk hu P hn
  refine ⟨w,R,hw,hc,hr,he,?_⟩
  intro H hH B u hv a
  exact ht H hH B u hv
    (fun i => concrete_kernel_density hp (hp.trans_le hpk) (hw i))
    (fun i => concrete_gap (κ := κ) hp (hw i) (B i)
      (concrete_kernel_ae hp (hp.trans_le hpk) (hw i)))

#print axioms polynomial_concrete
end Helson
