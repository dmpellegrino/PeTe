import BHProgressions.ZZDegreeTail
import BHProgressions.ZZCoefficientNorm
import BHProgressions.ZReflection

/-! Rigidity on the actual full torus for nonzero coefficient supports
of cardinality at least three, without assumed concentration/reflection
inequalities. The cutoff here depends on the actual support cardinality.
The reduction from the prescribed N to all smaller support sizes and the
one/two-term cases are separate. -/
namespace BHProgressions.MainTorus
open ConcentrationTorus CoefficientNorm

theorem s_ge_three_quarters (m : ℕ) (hm : 3 ≤ m) : (3/4:ℝ) ≤ s m := by
  have hmR : (3:ℝ) ≤ (m:ℝ) := by exact_mod_cast hm
  unfold s
  apply (le_div_iff₀ (show 0 < (m:ℝ)+1 by positivity)).2
  linarith

/-- Normalized rigidity on the actual frequency support. -/
theorem rigidity_normalized {d m : ℕ} (S : Finset (Exponent d))
    (c : Exponent d → ℂ) (hm : 3 ≤ m) (hbox : Parseval.Bounded m S)
    (hN : 3 ≤ S.card) (hnz : ∀ j ∈ S, c j ≠ 0)
    (hE : Deletion.energy S c = 1)
    (hcut : Int.ceil (Real.log (S.card:ℝ) /
      Real.log (1+DegreeTail.theta S.card)) + 1 ≤ (m:ℤ))
    (hComp : (ConcentrationTorus.q S c)^2 ≤ coefficientSq m S c) :
    ∃ a ∈ S, MainReduction.progressionCenter S a ∧
      ∀ j ∈ S, j ≠ a → ‖c j‖ < ‖c a‖ := by
  have hm0 : 0 < m := by omega
  have hDef := hComp.trans (coefficientSq_unit_energy m hm0 S c hE)
  have hEm : MainReduction.energy S c = 1 := hE
  have h2 : 2 ≤ S.card := by omega
  apply MainReduction.centered_unique_max_of_estimates S c (DegreeTail.kappa S.card)
    h2 hnz hEm (DegreeTail.kappa_lt_half S.card hN)
  · intro a ha hmax
    have htail := DegreeTail.small_tail S c hm0 hbox hN hE hcut hDef a hmax
    have hsplit := MainReduction.energy_split S c ha
    rw [hEm] at hsplit
    linarith
  · intro a ha hno hpos
    have hbox' : ∀ ν ∈ S, ∀ j, -(m:ℤ) ≤ ν j ∧ ν j ≤ (m:ℤ) := by
      intro ν hν j
      obtain ⟨hlo, hhi⟩ := hbox ν hν j
      exact ⟨(neg_nonpos.mpr (by positivity : 0 ≤ (m:ℤ))).trans hlo, hhi⟩
    have hbound : ∀ z : Fin d → Circle,
        ‖ZReflection.torusTrig S c z‖^2 ≤ (ZReflection.powerMass S c (s m))^(1/s m) := by
      intro z
      have h := pointwise_sq_le S c z
      rw [Complex.normSq_eq_norm_sq] at h
      exact h.trans hComp
    exact ZReflection.torus_nonprogression_tail S c a (s m) ha h2 hnz hno hEm hbox'
      (s_ge_three_quarters m hm) (s_le_one m) hbound

/-- Same rigidity statement for arbitrary nonzero coefficients.
Normalization preserves support, comparison and strict ordering of moduli. -/
theorem rigidity {d m : ℕ} (S : Finset (Exponent d)) (c : Exponent d → ℂ)
    (hm : 3 ≤ m) (hbox : Parseval.Bounded m S)
    (hN : 3 ≤ S.card) (hnz : ∀ j ∈ S, c j ≠ 0)
    (hcut : Int.ceil (Real.log (S.card:ℝ) /
      Real.log (1+DegreeTail.theta S.card)) + 1 ≤ (m:ℤ))
    (hComp : (ConcentrationTorus.q S c)^2 ≤ coefficientSq m S c) :
    ∃ a ∈ S, MainReduction.progressionCenter S a ∧
      ∀ j ∈ S, j ≠ a → ‖c j‖ < ‖c a‖ := by
  have hm0 : 0 < m := by omega
  obtain ⟨j, hj⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
  have hE := energy_pos_of_nonzero S c ⟨j, hj, hnz j hj⟩
  let b := normalized S c
  have hbnz : ∀ j ∈ S, b j ≠ 0 :=
    fun i hi => (normalized_nonzero_iff S c hE i).2 (hnz i hi)
  have hbComp : (ConcentrationTorus.q S b)^2 ≤ coefficientSq m S b :=
    (normalized_comparison_iff m hm0 S c TorusNorm.torusChi TorusNorm.torusChi_unit hE).2 hComp
  obtain ⟨a, ha, hcentre, hmax⟩ := rigidity_normalized S b hm hbox hN hbnz
    (normalized_energy S c hE) hcut hbComp
  refine ⟨a, ha, hcentre, ?_⟩
  intro i hi hne
  have hp : 0 < ‖normalizationScalar S c‖ :=
    norm_pos_iff.mpr (normalizationScalar_nonzero S c hE)
  have hh := hmax i hi hne
  change ‖normalizationScalar S c * c i‖ < ‖normalizationScalar S c * c a‖ at hh
  rw [norm_mul, norm_mul] at hh
  by_contra! hle
  exact (not_lt_of_ge (mul_le_mul_of_nonneg_left hle hp.le)) hh

/-- On a progression-free support of at least three nonzero coefficients,
the coefficient norm is strictly smaller than the supremum at the cutoff. -/
theorem strict_contractivity_of_progression_free {d m : ℕ}
    (S : Finset (Exponent d)) (c : Exponent d → ℂ)
    (hm : 3 ≤ m) (hbox : Parseval.Bounded m S)
    (hN : 3 ≤ S.card) (hnz : ∀ j ∈ S, c j ≠ 0)
    (hcut : Int.ceil (Real.log (S.card:ℝ) /
      Real.log (1+DegreeTail.theta S.card)) + 1 ≤ (m:ℤ))
    (hfree : ∀ a ∈ S, ¬ MainReduction.progressionCenter S a) :
    coefficientSq m S c < (ConcentrationTorus.q S c)^2 := by
  by_contra! hc
  obtain ⟨a, ha, hcenter, _⟩ := rigidity S c hm hbox hN hnz hcut hc
  exact hfree a ha hcenter

end BHProgressions.MainTorus
#print axioms BHProgressions.MainTorus.s_ge_three_quarters
#print axioms BHProgressions.MainTorus.rigidity_normalized
#print axioms BHProgressions.MainTorus.rigidity
#print axioms BHProgressions.MainTorus.strict_contractivity_of_progression_free
