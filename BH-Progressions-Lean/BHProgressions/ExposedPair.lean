import Mathlib.Algebra.Group.AddChar
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-! Algebraic part of the exposed-pair lemma of arXiv:2610.36887.
The Fourier/Haar bridge still has to be formalized separately. -/

open scoped BigOperators

namespace BHProgressions.ExposedPair

/-- Equality of the maximal difference of two bounded integer coordinates
forces both endpoints to be extremal. -/
theorem integer_extremes (x y lo hi : ℤ) (hx : x ≤ hi) (hy : lo ≤ y)
    (h : x - y = hi - lo) : x = hi ∧ y = lo := by
  omega

/-- A separating additive functional on the finite support suffices to
make its maximal difference unique. This is the algebraic core of the
lexicographic extreme-pair argument. The separating functional is explicit
as a hypothesis, not an axiom. -/
theorem unique_difference_of_separating_functional
    {G : Type*} [AddCommGroup G] (S : Finset G) (φ : G →+ ℤ)
    (lo hi : G) (hlo : lo ∈ S) (hhi : hi ∈ S)
    (hmin : ∀ x ∈ S, φ lo ≤ φ x)
    (hmax : ∀ x ∈ S, φ x ≤ φ hi)
    (hinj : ∀ x ∈ S, ∀ y ∈ S, φ x = φ y → x = y) :
    ∀ x ∈ S, ∀ y ∈ S, x - y = hi - lo → x = hi ∧ y = lo := by
  intro x hx y hy h
  have hφ := congrArg φ h
  simp only [map_sub] at hφ
  obtain ⟨hx', hy'⟩ := integer_extremes (φ x) (φ y) (φ lo) (φ hi)
    (hmax x hx) (hmin y hy) hφ
  exact ⟨hinj x hx hi hhi hx', hinj y hy lo hlo hy'⟩

/-- Finite autocorrelation of the polynomial coefficient array at δ.
No measure-theoretic identity is assumed in this definition. -/
noncomputable def autocorrelation {G : Type*} [AddCommGroup G] [DecidableEq G]
    (S : Finset G) (a : G → ℂ) (δ : G) : ℂ :=
  ∑ x ∈ S, ∑ y ∈ S, if x - y = δ then a x * star (a y) else 0

/-- A unique difference contributes exactly its one ordered coefficient pair
to the finite autocorrelation. -/
theorem autocorrelation_unique_pair
    {G : Type*} [AddCommGroup G] [DecidableEq G] (S : Finset G)
    (a : G → ℂ) (lo hi : G) (hlo : lo ∈ S) (hhi : hi ∈ S)
    (hu : ∀ x ∈ S, ∀ y ∈ S, x - y = hi - lo → x = hi ∧ y = lo) :
    autocorrelation S a (hi - lo) = a hi * star (a lo) := by
  unfold autocorrelation
  calc
    _ = ∑ y ∈ S, if hi - y = hi - lo then a hi * star (a y) else 0 := by
      apply Finset.sum_eq_single hi
      · intro x hx hne
        apply Finset.sum_eq_zero
        intro y hy
        have hn : x - y ≠ hi - lo := fun h => hne (hu x hx y hy h).1
        simp [hn]
      · intro hn
        exact (hn hhi).elim
    _ = if hi - lo = hi - lo then a hi * star (a lo) else 0 := by
      apply Finset.sum_eq_single lo
      · intro y hy hne
        have hn : hi - y ≠ hi - lo := fun h => hne (hu hi hhi y hy h).2
        simp [hn]
      · intro hn
        exact (hn hlo).elim
    _ = a hi * star (a lo) := by simp

/-- At frequency zero the finite autocorrelation consists of the diagonal
coefficient products. -/
theorem autocorrelation_zero
    {G : Type*} [AddCommGroup G] [DecidableEq G] (S : Finset G)
    (a : G → ℂ) : autocorrelation S a 0 = ∑ x ∈ S, a x * star (a x) := by
  unfold autocorrelation
  apply Finset.sum_congr rfl
  intro x hx
  calc
    _ = if x - x = 0 then a x * star (a x) else 0 := by
      apply Finset.sum_eq_single x
      · intro y hy hne
        have hn : x - y ≠ 0 := fun h => hne (sub_eq_zero.mp h).symm
        simp [hn]
      · intro hn
        exact (hn hx).elim
    _ = a x * star (a x) := by simp

end BHProgressions.ExposedPair

#print axioms BHProgressions.ExposedPair.integer_extremes
#print axioms BHProgressions.ExposedPair.unique_difference_of_separating_functional
#print axioms BHProgressions.ExposedPair.autocorrelation_unique_pair
#print axioms BHProgressions.ExposedPair.autocorrelation_zero
