import FiberPolynomial
import FiberEntropy
import HeadLaw
import IntegralSupport

noncomputable section
namespace Helson
open MeasureTheory MvPolynomial Finset

variable {n : ℕ} {p κ : ℝ}

/-- An entropy bound for each slice, including slices of zero mass. -/
theorem fiber_bound (hp : 1 < p) (hk : 1 < κ)
    (P : MvPolynomial (Fin (n+1)) ℂ) {z : ℂ} (hz : ‖z‖ < 1)
    (ih : ∀ Q : MvPolynomial (Fin n) ℂ,
      (∫ y, polynomialDensity κ Q y ∂bergmanLaw n p) = 1 →
      0 ≤ jointDeficit p (polynomialDensity κ Q)) :
    let a := polynomialMarginal p κ P 0 z
    (∫ y : Fin n → ℂ, ent (polynomialDensity κ P (Fin.cons z y))
      (∏ i, diskV p ((Fin.cons z y : Fin (n+1) → ℂ) i)) ∂bergmanLaw n p) ≤
      ent a (diskV p z) - a * (n * (p/(p-1))) := by
  intro a
  let q := fun y : Fin n → ℂ => polynomialDensity κ P (Fin.cons z y)
  have hm : (∫ y, q y ∂bergmanLaw n p) = a := (head_marginal hp _
    (polynomial_cont hk P) z).symm
  have hq (y) : 0 ≤ q y := polynomial_nonneg _ _ _
  have ha : 0 ≤ a := (integral_nonneg hq).trans hm.le
  have hw (y : Fin n → ℂ) :
      (∏ i, diskV p ((Fin.cons z y : Fin (n+1) → ℂ) i)) =
      diskV p z * ∏ i, diskV p (y i) := by
    rw [Fin.prod_univ_succ]
    simp
  simp_rw [hw]
  rcases eq_or_lt_of_le ha with h|h
  · have he := ent_zero_fiber q (fun y => diskV p z * ∏ i, diskV p (y i)) hq
      (joint_cont_integrable hp (density_cont_fiber hk P z)) (hm.trans h.symm)
    rw [← h]
    simp only [q] at he
    rw [he]
    simp [ent]
  obtain ⟨Q,hQ⟩ := normalized_fiber hk P z h
  have hn : (∫ y, polynomialDensity κ Q y ∂bergmanLaw n p) = 1 := by
    unfold q at hm
    simp_rw [hQ, integral_const_mul] at hm
    exact mul_left_cancel₀ h.ne' (hm.trans (mul_one _).symm)
  have hb : ∀ᵐ y ∂bergmanLaw n p, (∏ i, diskV p (y i)) ≠ 0 := by
    filter_upwards [interior_ae n hp] with y hy
    exact (prod_pos fun i _ => diskV_pos p (hy i)).ne'
  have he := ent_fiber_ae a (diskV p z) (polynomialDensity κ Q)
    (fun y => ∏ i, diskV p (y i)) (diskV_pos p hz).ne' hb
    (joint_cont_integrable hp (polynomial_cont hk Q)) hn
    (joint_ent_integrable hp (polynomial_cont hk Q) (polynomial_nonneg κ Q))
  simp_rw [hQ]
  rw [he]
  have hi := ih Q hn
  unfold jointDeficit deficit at hi
  linarith only [mul_nonneg ha hi]

#print axioms fiber_bound
end Helson
