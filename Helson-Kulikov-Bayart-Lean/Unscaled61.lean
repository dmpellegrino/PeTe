import Marginal61
noncomputable section
namespace Helson
open MeasureTheory Real Finset MvPolynomial
variable {n : ℕ} {p κ : ℝ}

theorem unscaled61 (hp : 1 < p) (hk : p ≤ κ) (hu : κ ≤ 2)
    (P : MvPolynomial (Fin n) ℂ) {Z : ℝ}
    (hn : ∫ y, polynomialDensity κ P y ∂bergmanLaw n p = Z) :
    let Q := normPoly61 κ Z P
    logPair p κ P ≤ Z * (2*orbitGain p (polynomialDensity κ Q) +
      multiplierConstant*log (exp 1/(p-1)) +
      multiplierConstant/(p-1)^2*marginalLoss p (polynomialMarginal p κ Q)) := by
  have h := polynomial_nonneg κ P
  rcases (show 0 ≤ Z by rw [← hn]; exact integral_nonneg h).eq_or_lt with hz|hz
  · intro Q
    have e := (integral_eq_zero_iff_of_nonneg h
      (joint_cont_integrable hp (polynomial_cont (hp.trans_le hk) P))).mp (hn.trans hz.symm)
    have f : (fun y => powerDual κ (eval y P) * eval y (logMultiplier P)) =ᵐ[bergmanLaw n p]
        (fun _ => (0:ℂ)) := by
      filter_upwards [e] with y hy
      have z : eval y P = 0 := by
        by_contra hn'
        exact (rpow_pos_of_pos (norm_pos_iff.mpr hn') κ).ne' hy
      simp [z,powerDual]
    rw [logPair,integral_congr_ae f,integral_zero,Complex.zero_re,← hz,zero_mul]
  exact scaled_multiplier61 hp hk hu P hn hz

theorem loss_integrable61 (hp : 1 < p) (hk : 1 < κ) (hu : κ ≤ 2)
    (P : MvPolynomial (Fin n) ℂ) (S : Finset (Fin n)) :
    Integrable (fun x => marg61 p (polynomialDensity κ P) S x *
      marginalLoss p (polynomialMarginal p κ (section61 p κ P S x))) (bergmanLaw n p) := by
  unfold marginalLoss
  simp_rw [Finset.mul_sum]
  apply integrable_finset_sum
  intro i _
  by_cases hi : i ∈ S
  · simp_rw [frozen61 hp hk P S hi,mul_zero]
    exact integrable_zero _ _ _
  exact (set_increment61 hp hk hu P S hi).1

#print axioms unscaled61
#print axioms loss_integrable61
end Helson
