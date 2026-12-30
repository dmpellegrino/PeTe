import PolynomialControl
noncomputable section
namespace Helson
open MeasureTheory Real MvPolynomial

theorem empty60 {p κ : ℝ} (hp : 1 < p) (hk : 1 < κ) (P : MvPolynomial (Fin 0) ℂ) :
    logPair p κ P = 0 ∧ orbitGain p (polynomialDensity κ P) = 0 := by
  constructor
  · have h (a : Fin 0 →₀ ℕ) : a.degree = 0 := by
      have e : a = 0 := by ext i; exact Fin.elim0 i
      simp [e]
    simp [logPair,logMultiplier,degreeSymbol,h]
  · letI := bergman_law_probability 0 hp
    let q := polynomialDensity κ P
    have e : orbitMean q = q := by
      funext y
      have h := orbit_mass hp (polynomial_cont hk P) (polynomial_nonneg κ P)
      have f (u : (Fin 0 → ℂ) → ℝ) : (∫ z, u z ∂bergmanLaw 0 p) = u y := by
        calc
          _ = ∫ _z, u y ∂bergmanLaw 0 p := integral_congr_ae
            (Filter.Eventually.of_forall fun z => congrArg u (Subsingleton.elim z y))
          _ = _ := by simp
      rw [f,f] at h
      exact h
    change jointDeficit p (orbitMean q) - jointDeficit p q = 0
    rw [e,sub_self]
end Helson
