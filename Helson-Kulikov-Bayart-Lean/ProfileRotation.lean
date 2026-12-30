import DifferentialProfile
import GeometryRotation

noncomputable section
namespace Helson
open MeasureTheory MvPolynomial
open scoped Real

variable {n : ℕ} {p κ : ℝ}

/-- The local differential inequality for unnormalized smooth marginals. -/
def MarginalProfile (p κ : ℝ) (n : ℕ) : Prop :=
  ∀ m ≤ n, ∀ P : MvPolynomial (Fin m) ℂ,
    (∫ y, polynomialDensity κ P y ∂bergmanLaw m p) = 1 →
    ∀ j : Fin m, ∀ ρ ∈ Set.Ioc (0:ℝ) 1,
      LevelProfile p (fun z => diskV p z * smoothMarginal p κ ρ P j z)

theorem geometry_of_profile (hp : 1 < p) (hk : 1 < κ) (hu : κ ≤ 2)
    (h : MarginalProfile p κ n) : DiskGeometry p κ n := by
  intro m hm P hn j ρ hρ f
  have cf : Continuous f := smooth_cont hp hk hρ.1 P j
  have hg (z : ℂ) : polynomialMarginal p κ P j z ≤ f z := by
    have h1 := Real.sqrt_pos.mpr hρ.1
    have h2 : Real.sqrt ρ ≤ 1 := by simpa using Real.sqrt_le_sqrt hρ.2
    have hb := (smooth_sandwich hp hk hu h1 h2 P j z).1
    rwa [Real.sq_sqrt hρ.1.le] at hb
  have ha := mass_pos_of_majorant hp (poly_marginal_cont hp hk P j)
    (poly_marginal_mass hp hk P hn j) cf hg
  have ho := divide_levels ha (levels_of_profile hp cf (h m hm P hn j ρ hρ))
  simpa only [mul_div_assoc] using ho

theorem rotation_of_profile (hp : 1 < p) (hpk : p ≤ κ) (hu : κ ≤ 2)
    (P : MvPolynomial (Fin n) ℂ)
    (hn : ∫ y, polynomialDensity κ P y ∂bergmanLaw n p = 1)
    (ho : MarginalProfile p κ n) :
    let g := polynomialMarginal p κ P
    let L := marginalLoss p g
    let K := stabilityConstant 1632
    ∃ (w : Fin n → ℂ) (R : ℝ), (∀ j, ‖w j‖ < 1) ∧ centeredAt p g w ∧
      1 ≤ R ∧ scale (radii w) (diskK w) (1/R) = (Real.log R)^4 ∧
      (∑ j, ∫ z in escapeSet p (g j) (w j) 4, g j z ∂bergman p) ≤ (4*K)*L ∧
      Real.sqrt (cutoff R) * commonOverlap p (tensorDensity g) ≤ 80 * Real.exp (2*K*L) ∧
      (∫ s in (1/cutoff R)..1, ‖poissonPair p κ P s‖/s) ≤
        5*(4*(L+2*K*L+1)/((1/80)*(1/(20*π))))^(1/4 : ℝ) := by
  exact rotation_of_disk_geometry hp hpk hu P hn
    (geometry_of_profile hp (hp.trans_le hpk) hu ho)

#print axioms geometry_of_profile
#print axioms rotation_of_profile
end Helson
