import JointStep
import RegularizedStability

noncomputable section
namespace Helson
open MeasureTheory MvPolynomial

/-- A single geometric assertion, quantified over normalized polynomials
in at most n variables, suffices for the induction on slices. -/
def DiskGeometry (p κ : ℝ) (n : ℕ) : Prop :=
  ∀ m ≤ n, ∀ P : MvPolynomial (Fin m) ℂ,
    (∫ y, polynomialDensity κ P y ∂bergmanLaw m p) = 1 →
    ∀ j : Fin m, RegularizedOrder p κ P j

variable {n : ℕ} {p κ : ℝ}

theorem joint_nonneg (hp : 1 < p) (hk : 1 < κ) (hu : κ ≤ 2)
    (ho : DiskGeometry p κ n) (P : MvPolynomial (Fin n) ℂ)
    (hn : ∫ y, polynomialDensity κ P y ∂bergmanLaw n p = 1) :
    0 ≤ jointDeficit p (polynomialDensity κ P) := by
  induction n with
  | zero => exact (joint_zero_dim hp _ hn).ge
  | succ n ih =>
    have ht : DiskGeometry p κ n := fun m h => ho m (h.trans (Nat.le_succ n))
    have h := (regularized_cuts hp hk hu P hn 0 (ho _ le_rfl P hn 0)).2
    exact h.trans (joint_dominates_head hp hk P hn (ih ht))

theorem head_deficit_bound (hp : 1 < p) (hk : 1 < κ) (hu : κ ≤ 2)
    (ho : DiskGeometry p κ n) (P : MvPolynomial (Fin (n+1)) ℂ)
    (hn : ∫ y, polynomialDensity κ P y ∂bergmanLaw (n+1) p = 1) :
    diskDeficit p (polynomialMarginal p κ P 0) ≤ jointDeficit p (polynomialDensity κ P) :=
  joint_dominates_head hp hk P hn (joint_nonneg hp hk hu ho)

#print axioms joint_nonneg
#print axioms head_deficit_bound
end Helson
