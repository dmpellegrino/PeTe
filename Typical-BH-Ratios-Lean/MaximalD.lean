import FlipD
import RealPolyD
namespace TypicalBH
open MeasureTheory Real Radial Finset
noncomputable section
variable {m n : ℕ}
abbrev IdxD (m n : ℕ) := ↥(full m n)
def overD (S : Finset (Fin n)) (w : IdxD m n → ℝ) (t : ℝ) : Set (VecD m n) :=
  {a | ∃ x : CubeD n, t < |∑ α, a α * w α * ∏ j ∈ S, (x j).val ^ α.val j|}

lemma overMeasD (S : Finset (Fin n)) (w : IdxD m n → ℝ) (t : ℝ) :
    MeasurableSet (overD S w t) := by
  unfold overD
  rw [Set.setOf_exists]
  apply IsOpen.measurableSet
  apply isOpen_iUnion
  intro x
  exact isOpen_lt continuous_const (by fun_prop)

def cutD (w : IdxD m n → ℝ) (i : Fin n) (j : ℕ) (α : IdxD m n) :=
  if α.val i ≤ j then w α else 0

def reflectD (i : Fin n) (j : ℕ) (a : VecD m n) : VecD m n :=
  WithLp.toLp 2 (fun α => (if α.val i ≤ j then (1:ℝ) else -1)*a α)

lemma invariantD (S : Finset (Fin n)) (w : IdxD m n → ℝ) (i : Fin n) (t : ℝ)
    (j k : ℕ) (hk : k ≤ j) (a : VecD m n) :
    reflectD i j a ∈ overD S (cutD w i k) t ↔ a ∈ overD S (cutD w i k) t := by
  have eq (α : IdxD m n) : reflectD i j a α * cutD w i k α = a α * cutD w i k α := by
    by_cases h : α.val i ≤ k
    · simp [reflectD,h.trans hk]
    · simp [cutD,h]
  simp only [overD,Set.mem_setOf_eq,eq]
end
end TypicalBH
