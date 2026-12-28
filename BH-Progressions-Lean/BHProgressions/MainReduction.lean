import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Finset.Max
import Mathlib.Tactic
/-! Finite-support assembly of Theorem A. The concentration and analytic
reflection estimates are explicit hypotheses, not extra axioms. -/
open scoped BigOperators
namespace BHProgressions.MainReduction
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

def progressionCenter (S : Finset G) (a : G) : Prop :=
  ∃ d : G, d ≠ 0 ∧ a - d ∈ S ∧ a + d ∈ S
noncomputable def energy (S : Finset G) (c : G → ℂ) : ℝ :=
  ∑ a ∈ S, ‖c a‖^2
noncomputable def tailEnergy (S : Finset G) (c : G → ℂ) (a : G) : ℝ :=
  energy (S.erase a) c

omit [AddCommGroup G] in
theorem energy_split (S : Finset G) (c : G → ℂ) {a : G} (ha : a ∈ S) :
    tailEnergy S c a + ‖c a‖^2 = energy S c := by
  unfold tailEnergy energy
  exact Finset.sum_erase_add S (fun j => ‖c j‖^2) ha

omit [AddCommGroup G] in
theorem coefficient_sq_le_tail (S : Finset G) (c : G → ℂ)
    {a j : G} (hj : j ∈ S) (hne : j ≠ a) :
    ‖c j‖^2 ≤ tailEnergy S c a := by
  have hj' : j ∈ S.erase a := Finset.mem_erase.mpr ⟨hne, hj⟩
  unfold tailEnergy energy
  exact Finset.single_le_sum (fun x _ => sq_nonneg ‖c x‖) hj'

omit [AddCommGroup G] in
theorem positive_tail (S : Finset G) (c : G → ℂ) {a : G}
    (ha : a ∈ S) (hcard : 2 ≤ S.card) (hnz : ∀ j ∈ S, c j ≠ 0) :
    0 < tailEnergy S c a := by
  have hc : 0 < (S.erase a).card := by
    rw [Finset.card_erase_of_mem ha]
    omega
  obtain ⟨j, hj⟩ := Finset.card_pos.mp hc
  obtain ⟨hne, hjS⟩ := Finset.mem_erase.mp hj
  have hjNorm : 0 < ‖c j‖ := norm_pos_iff.mpr (hnz j hjS)
  have hs : 0 < ‖c j‖^2 := by positivity
  exact lt_of_lt_of_le hs (coefficient_sq_le_tail S c hjS hne)

omit [AddCommGroup G] in
theorem unique_largest_of_small_tail (S : Finset G) (c : G → ℂ) {a : G}
    (ha : a ∈ S) (henergy : energy S c = 1)
    (htail : tailEnergy S c a < 1/2) :
    ∀ j ∈ S, j ≠ a → ‖c j‖ < ‖c a‖ := by
  intro j hj hne
  have hs := energy_split S c ha
  rw [henergy] at hs
  have hjSq := coefficient_sq_le_tail S c hj hne
  have hstrict : ‖c j‖^2 < ‖c a‖^2 := by linarith
  by_contra! hge
  have hprod := mul_nonneg (sub_nonneg.mpr hge)
    (add_nonneg (norm_nonneg (c j)) (norm_nonneg (c a)))
  nlinarith

/-- Conditional assembly of Theorem A(3) on the genuine nonzero support. -/
theorem centered_unique_max_of_estimates
    (S : Finset G) (c : G → ℂ) (kappa : ℝ)
    (hcard : 2 ≤ S.card) (hnz : ∀ j ∈ S, c j ≠ 0)
    (henergy : energy S c = 1) (hkappa : kappa < 1/2)
    (hConc : ∀ a ∈ S, (∀ j ∈ S, ‖c j‖ ≤ ‖c a‖) →
      tailEnergy S c a < kappa)
    (hRefl : ∀ a ∈ S, ¬ progressionCenter S a →
      0 < tailEnergy S c a → kappa ≤ tailEnergy S c a) :
    ∃ a ∈ S, progressionCenter S a ∧
      ∀ j ∈ S, j ≠ a → ‖c j‖ < ‖c a‖ := by
  have hpos : 0 < S.card := by omega
  obtain ⟨a, ha, hmax⟩ := Finset.exists_max_image S (fun j => ‖c j‖)
    (Finset.card_pos.mp hpos)
  have htail := hConc a ha hmax
  have hcenter : progressionCenter S a := by
    by_contra hn
    have hlow := hRefl a ha hn (positive_tail S c ha hcard hnz)
    exact (not_lt_of_ge hlow) htail
  exact ⟨a, ha, hcenter, unique_largest_of_small_tail S c ha henergy
    (htail.trans hkappa)⟩

/-- Conditional final step of the equality case on progression-free support. -/
theorem monomial_of_progression_free_estimates
    (S : Finset G) (c : G → ℂ) (kappa : ℝ)
    (hnz : ∀ j ∈ S, c j ≠ 0) (henergy : energy S c = 1)
    (hkappa : kappa < 1/2)
    (hFree : ∀ a ∈ S, ¬ progressionCenter S a)
    (hConc : ∀ a ∈ S, (∀ j ∈ S, ‖c j‖ ≤ ‖c a‖) →
      tailEnergy S c a < kappa)
    (hRefl : ∀ a ∈ S, ¬ progressionCenter S a →
      0 < tailEnergy S c a → kappa ≤ tailEnergy S c a) : S.card = 1 := by
  have hpos : 0 < S.card := by
    by_contra! hn
    have hz : S.card = 0 := by omega
    have he : S = ∅ := Finset.card_eq_zero.mp hz
    simp [he, energy] at henergy
  by_contra hneq
  have hcard : 2 ≤ S.card := by omega
  obtain ⟨a, ha, hcenter, _⟩ :=
    centered_unique_max_of_estimates S c kappa hcard hnz henergy hkappa hConc hRefl
  exact hFree a ha hcenter

end BHProgressions.MainReduction
#print axioms BHProgressions.MainReduction.energy_split
#print axioms BHProgressions.MainReduction.coefficient_sq_le_tail
#print axioms BHProgressions.MainReduction.positive_tail
#print axioms BHProgressions.MainReduction.unique_largest_of_small_tail
#print axioms BHProgressions.MainReduction.centered_unique_max_of_estimates
#print axioms BHProgressions.MainReduction.monomial_of_progression_free_estimates
