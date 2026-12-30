import FiberBound
import RealMean

noncomputable section
namespace Helson
open MeasureTheory MvPolynomial Finset

variable {p κ : ℝ} {n : ℕ}

theorem joint_dominates_head (hp : 1 < p) (hk : 1 < κ)
    (P : MvPolynomial (Fin (n+1)) ℂ)
    (hn : ∫ y, polynomialDensity κ P y ∂bergmanLaw (n+1) p = 1)
    (ih : ∀ Q : MvPolynomial (Fin n) ℂ,
      (∫ y, polynomialDensity κ Q y ∂bergmanLaw n p) = 1 →
      0 ≤ jointDeficit p (polynomialDensity κ Q)) :
    diskDeficit p (polynomialMarginal p κ P 0) ≤ jointDeficit p (polynomialDensity κ P) := by
  letI := bergman_probability hp
  letI := bergman_law_probability n hp
  let T := fun zy : ℂ × (Fin n → ℂ) => (Fin.cons zy.1 zy.2 : Fin (n+1) → ℂ)
  let E := fun y : Fin (n+1) → ℂ => ent (polynomialDensity κ P y) (∏ i, diskV p (y i))
  let a := polynomialMarginal p κ P 0
  let A := fun z => ent (a z) (diskV p z)
  let c := (n:ℝ)*(p/(p-1))
  have ht : MeasurePreserving T ((bergman p).prod (bergmanLaw n p)) (bergmanLaw (n+1) p) :=
    cons_preserving hp n
  have ie : Integrable E (bergmanLaw (n+1) p) :=
    joint_ent_integrable hp (polynomial_cont hk P) (polynomial_nonneg κ P)
  have it := (ht.integrable_comp ie.aestronglyMeasurable).mpr ie
  have int : (∫ y, E y ∂bergmanLaw (n+1) p) =
      ∫ z, ∫ y : Fin n → ℂ, E (Fin.cons z y) ∂bergmanLaw n p ∂bergman p := by
    have me : AEStronglyMeasurable E (Measure.map T ((bergman p).prod (bergmanLaw n p))) := by
      rw [ht.map_eq]
      exact ie.aestronglyMeasurable
    have he := integral_map ht.measurable.aemeasurable me
    rw [ht.map_eq] at he
    exact he.trans (integral_prod _ it)
  have ca := poly_marginal_cont hp hk P 0
  have ia : Integrable a (bergman p) := disk_cont_integrable hp ca.continuousOn
  have iA : Integrable A (bergman p) := ent_integrable ca.measurable
    (poly_marginal_nonneg p κ P 0) (disk_bdd hp ca) (disk_log_integrable hp)
    ((disk_interior hp).mono fun _ => diskV_pos p)
  have hle : (∫ y, E y ∂bergmanLaw (n+1) p) ≤ ∫ z, A z - a z * c ∂bergman p := by
    rw [int]
    apply integral_mono_ae it.integral_prod_left (iA.sub (ia.mul_const _))
    filter_upwards [disk_interior hp] with z hz
    exact fiber_bound hp hk P hz ih
  have na : ∫ z, a z ∂bergman p = 1 := poly_marginal_mass hp hk P hn 0
  rw [integral_sub iA (ia.mul_const _), integral_mul_const, na, one_mul] at hle
  change -(∫ z, A z ∂bergman p) - p/(p-1) ≤
    -(∫ y, E y ∂bergmanLaw (n+1) p) - ((↑(n+1 : ℕ) : ℝ) * (p/(p-1)))
  rw [Nat.cast_add, Nat.cast_one]
  unfold c at hle
  linarith only [hle]

theorem joint_zero_dim (hp : 1 < p) (f : (Fin 0 → ℂ) → ℝ)
    (hf : ∫ y, f y ∂bergmanLaw 0 p = 1) : jointDeficit p f = 0 := by
  letI := bergman_law_probability 0 hp
  have he (y : Fin 0 → ℂ) : f y = 1 := by
    have ht : f = fun _ => f y := funext fun x => congrArg f (Subsingleton.elim x y)
    rw [ht] at hf
    simpa using hf
  simp [jointDeficit, deficit, ent, he]

#print axioms joint_dominates_head
#print axioms joint_zero_dim
end Helson
