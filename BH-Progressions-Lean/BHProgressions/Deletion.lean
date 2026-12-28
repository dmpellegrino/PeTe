import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Finset.Max
import Mathlib.Tactic

/-! Removing the smaller coefficient of an exposed pair. The value
of the polynomial supremum norm on each finite support is passed as q.
Its triangle inequality and exposed-pair inequality are stated explicitly. -/

open scoped BigOperators
namespace BHProgressions.Deletion
variable {G : Type*} [DecidableEq G]

noncomputable def energy (S : Finset G) (c : G → ℂ) : ℝ :=
  ∑ x ∈ S, ‖c x‖^2

noncomputable def deficit (S : Finset G) (c : G → ℂ) (q : Finset G → ℝ) : ℝ :=
  (q S)^2 - energy S c

omit [DecidableEq G] in
theorem energy_nonneg (S : Finset G) (c : G → ℂ) : 0 ≤ energy S c := by
  unfold energy
  exact Finset.sum_nonneg (fun x _ => sq_nonneg ‖c x‖)

theorem energy_erase (S : Finset G) (c : G → ℂ) {x : G} (hx : x ∈ S) :
    energy (S.erase x) c + ‖c x‖^2 = energy S c := by
  unfold energy
  exact Finset.sum_erase_add S (fun x => ‖c x‖^2) hx

omit [DecidableEq G] in
/-- Cauchy–Schwarz bounds the square of the coefficient l1 norm by
the product of support cardinality and coefficient energy. -/
theorem l1_sq_le (S : Finset G) (c : G → ℂ) :
    (∑ x ∈ S, ‖c x‖)^2 ≤ energy S c * (S.card : ℝ) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq S (fun x => ‖c x‖) (fun _ => (1:ℝ))
  simpa [energy, nsmul_eq_mul] using h

omit [DecidableEq G] in
/-- The manuscript's q ≤ √N follows from the support bound, normalized
energy and the triangle inequality with the coefficient l1 norm. -/
theorem norm_le_sqrt_card_bound (S : Finset G) (c : G → ℂ) (q N : ℝ)
    (hq : 0 ≤ q) (hq1 : q ≤ ∑ x ∈ S, ‖c x‖)
    (hE : energy S c ≤ 1) (hcard : (S.card : ℝ) ≤ N) :
    q ≤ Real.sqrt N := by
  have hL : 0 ≤ ∑ x ∈ S, ‖c x‖ := Finset.sum_nonneg (fun x _ => norm_nonneg _)
  have hq2 : q^2 ≤ (∑ x ∈ S, ‖c x‖)^2 := by
    have h := mul_nonneg (sub_nonneg.mpr hq1) (add_nonneg hL hq)
    nlinarith
  have hbound : energy S c * (S.card : ℝ) ≤ N := by
    calc
      _ ≤ 1 * (S.card : ℝ) := mul_le_mul_of_nonneg_right hE (by positivity)
      _ ≤ N := by simpa using hcard
  have hqN : q^2 ≤ N := hq2.trans ((l1_sq_le S c).trans hbound)
  simpa only [Real.sqrt_sq_eq_abs, abs_of_nonneg hq] using Real.sqrt_le_sqrt hqN

/-- The exact algebraic deficit step, before the estimate by 5√N√d. -/
theorem erased_deficit (S : Finset G) (c : G → ℂ) (q : Finset G → ℝ)
    {x : G} (hx : x ∈ S) (_hq : 0 ≤ q S)
    (hq' : 0 ≤ q (S.erase x)) (htriangle : q (S.erase x) ≤ q S + ‖c x‖) :
    deficit (S.erase x) c q ≤ deficit S c q + 2*q S*‖c x‖ + 2*‖c x‖^2 := by
  have hs := energy_erase S c hx
  have hsum : 0 ≤ q S + ‖c x‖ + q (S.erase x) := by
    linarith [norm_nonneg (c x)]
  have hsq := mul_nonneg (sub_nonneg.mpr htriangle) hsum
  unfold deficit
  nlinarith

omit [DecidableEq G] in
/-- From an exposed pair choose a deletion whose square mass is no larger
than the present deficit. -/
theorem exists_small_deletion (S : Finset G) (c : G → ℂ) (q : Finset G → ℝ)
    {x y : G} (hx : x ∈ S) (hy : y ∈ S)
    (hprod : ‖c x‖ * ‖c y‖ ≤ deficit S c q) :
    ∃ z ∈ S, ‖c z‖^2 ≤ deficit S c q := by
  by_cases h : ‖c x‖ ≤ ‖c y‖
  · refine ⟨x, hx, ?_⟩
    calc
      ‖c x‖^2 = ‖c x‖ * ‖c x‖ := by ring
      _ ≤ ‖c x‖ * ‖c y‖ := mul_le_mul_of_nonneg_left h (norm_nonneg _)
      _ ≤ deficit S c q := hprod
  · refine ⟨y, hy, ?_⟩
    have hyx : ‖c y‖ ≤ ‖c x‖ := le_of_not_ge h
    calc
      ‖c y‖^2 = ‖c y‖ * ‖c y‖ := by ring
      _ ≤ ‖c x‖ * ‖c y‖ := mul_le_mul_of_nonneg_right hyx (norm_nonneg _)
      _ ≤ deficit S c q := hprod

/-- One actual removal step on the finite coefficient support.
Analytic input: norm nonnegativity, the triangle inequality and the
exposed-pair bound. -/
theorem exists_erasure_deficit (S : Finset G) (c : G → ℂ) (q : Finset G → ℝ)
    (hq : ∀ T : Finset G, 0 ≤ q T)
    (htriangle : ∀ x ∈ S, q (S.erase x) ≤ q S + ‖c x‖)
    (hexposed : ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧
      ‖c x‖*‖c y‖ ≤ deficit S c q) :
    ∃ x ∈ S, (S.erase x).card + 1 = S.card ∧
      ‖c x‖^2 ≤ deficit S c q ∧
      deficit (S.erase x) c q ≤ deficit S c q + 2*q S*‖c x‖ + 2*‖c x‖^2 := by
  obtain ⟨x, hx, y, hy, _, hxy⟩ := hexposed
  obtain ⟨z, hz, hsq⟩ := exists_small_deletion S c q hx hy hxy
  refine ⟨z, hz, ?_, hsq, erased_deficit S c q hz (hq S) (hq _) (htriangle z hz)⟩
  have hp : 0 < S.card := Finset.card_pos.mpr ⟨z, hz⟩
  rw [Finset.card_erase_of_mem hz]
  omega

end BHProgressions.Deletion
#print axioms BHProgressions.Deletion.energy_nonneg
#print axioms BHProgressions.Deletion.energy_erase
#print axioms BHProgressions.Deletion.l1_sq_le
#print axioms BHProgressions.Deletion.norm_le_sqrt_card_bound
#print axioms BHProgressions.Deletion.erased_deficit
#print axioms BHProgressions.Deletion.exists_small_deletion
#print axioms BHProgressions.Deletion.exists_erasure_deficit
