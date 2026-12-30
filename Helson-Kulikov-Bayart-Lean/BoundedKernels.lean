import ResidualMoment
noncomputable section
namespace Helson
open MeasureTheory Real Set MvPolynomial
variable {n : ℕ} {p κ : ℝ}

theorem polynomial_bounded_kernels (hp : 1 < p) (hpk : p ≤ κ) (hu : κ ≤ 2)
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
      (∀ i, ∃ M : ℝ, ∀ᵐ z ∂bergman p, ‖B i z‖ ≤ M) →
      (∀ i, IntegrableOn (a.remainderEnergy hp G i) (Ici a.start)) →
      (∀ i, IntegrableOn (a.kernelEnergy i) (Ici a.start)) →
      logPair p κ P ≤ 2*(orbitGain p q + log (2 + partMass p R q g w) +
        scaleLoss L + errorMass p R g w) + 64*log (320/(p-1)) +
        2*H + rotationError L + 2*exp (-1) +
        (2/κ)*(2*(1+d)*a.weightedLoss hp G + (1+d⁻¹)*a.threeCosts hp G) := by
  intro g L q G d
  obtain ⟨w,R,hw,hc,hr,he,ht⟩ := polynomial_three_costs hp hpk hu P hn
  refine ⟨w,R,hw,hc,hr,he,?_⟩
  intro H hH B u hv a hB hj hk
  obtain ⟨C,hG⟩ := vector_bdd hp (hp.trans_le hpk) P
  have hi (i) : Integrable (a.window hp G i) (bergmanLaw (n+1) p) := by
    obtain ⟨M,hm⟩ := hB i
    exact (a.window_bound hp hw G i (a.residual_moment hp G i (hw i) hG hm)).1
  have hx (i) : Integrable (a.badCost i) (bergman p) := by
    obtain ⟨M,hm⟩ := hB i
    exact a.bad_integrable hp i (hw i) hm
  exact ht H hH B u hv hi hj hk hx

#print axioms polynomial_bounded_kernels
end Helson
