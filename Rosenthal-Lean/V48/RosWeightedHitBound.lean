import RosWeightedElementary
import RosWeightedSamplingSpec
open Finset
namespace RosWeighted
variable {X I : Type} [Fintype X] [DecidableEq X] [Nonempty X]
  [Fintype I] [DecidableEq I]

theorem elementaryMass_nonneg (p : I → ℝ) (hp : ∀ i, 0 ≤ p i) (k : ℕ) :
    0 ≤ elementaryMass p k :=
  sum_nonneg fun _ _ => prod_nonneg fun i _ => hp i

theorem factorial_exp_bound (k : ℕ) (hk : 0 < k) :
    ((k : ℝ) / Real.exp 1)^k ≤ (k.factorial : ℝ) := by
  have h := Real.pow_div_factorial_le_exp (x := (k : ℝ)) (Nat.cast_nonneg k) k
  have hfac : (0 : ℝ) < k.factorial := by positivity
  have he : 0 < (Real.exp 1)^k := by positivity
  rw [div_pow]
  apply (div_le_iff₀ he).2
  have hh := (div_le_iff₀ hfac).mp h
  rw [← Real.exp_nat_mul, mul_one]
  simpa [mul_comm] using hh

theorem elementaryMass_exp (p : I → ℝ) (hp : ∀ i, 0 ≤ p i)
    (k : ℕ) (hk : 0 < k) :
    elementaryMass p k ≤ (Real.exp 1 * (∑ i, p i) / k)^k := by
  have hfac := factorial_exp_bound k hk
  have hp' := elementaryMass_nonneg p hp k
  have h := elementaryMass_factorial p hp k
  have hpos : 0 < ((k : ℝ) / Real.exp 1 : ℝ)^k := by positivity
  apply (le_of_mul_le_mul_left _ hpos)
  calc
    _ ≤ (k.factorial : ℝ) * elementaryMass p k :=
      mul_le_mul_of_nonneg_right hfac hp'
    _ ≤ (∑ i, p i)^k := h
    _ = _ := by rw [← mul_pow]; congr 1; field_simp; ring

/-- Fixed-row incidence bound from the V48 proof, allowing different
target densities in all lists. -/
theorem incidence_mass_exp (H : Finset X) (A : I → Finset X) (k : ℕ)
    (hk : 0 < k) (u : ℝ) (hu : ∑ i, (((A i).card : ℝ) / Fintype.card X) ≤ u) :
    RosUnion.mass (incidenceEvent H A k) ≤ (Real.exp 1 * u / k)^(k * H.card) := by
  let p : I → ℝ := fun i => ((A i).card : ℝ) / Fintype.card X
  have hp : ∀ i, 0 ≤ p i := fun i => by dsimp [p]; positivity
  have h := elementaryMass_exp p hp k hk
  have hb : elementaryMass p k ≤ (Real.exp 1 * u / k)^k := by
    apply h.trans
    apply pow_le_pow_left₀ (by positivity)
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hu (Real.exp_pos _).le) (Nat.cast_nonneg _)
  rw [pow_mul]
  exact (incidence_mass_elementary H A k).trans
    (pow_le_pow_left₀ (elementaryMass_nonneg p hp k) hb H.card)

#print axioms incidence_mass_exp
end RosWeighted
