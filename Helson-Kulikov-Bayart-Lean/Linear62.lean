import Cross62
import Transport62
noncomputable section
namespace Helson
open MeasureTheory Real Finset
variable {n : ℕ} {p : ℝ} {q : (Fin n → ℂ) → ℝ}

theorem linear_single62 (hp : 1 < p) (cq : Continuous q) (hq : ∀ x, 0 ≤ q x)
    (S : Finset (Fin n)) (j : Fin n) :
    linear62 p (marg61 p q S) j =
      linear62 p (marg61 p q (if j ∈ S then {j} else ∅)) j := by
  let F := fun x : Fin n → ℂ => log (diskV p (x j))
  have mf : Measurable F := by unfold F diskV; fun_prop
  have hf (x y) : F (mask61 {j} x y) = F x := by simp [F,mask61]
  have cg := marg61_cont hp cq S
  have hg := marg61_nonneg p hq S
  have hi := lin_int62 hp (marg61_cont hp cg {j}) (marg61_nonneg p hg {j}) j
  have he : linear62 p (marg61 p q S) j =
      linear62 p (marg61 p (marg61 p q S) {j}) j :=
    (transport62 hp cg hg {j} mf hf hi).2
  have e : ({j} : Finset (Fin n)) ∩ S = if j ∈ S then {j} else ∅ := by
    ext k
    by_cases hj : j ∈ S <;> by_cases h : k = j <;> simp [h,hj]
  rw [he,cross62 hp cq S {j},e]

theorem linear_cancel62 (hp : 1 < p) (cq : Continuous q) (hq : ∀ x, 0 ≤ q x)
    (S T : Finset (Fin n)) :
    (∑ j, linear62 p (marg61 p q (S ∪ T)) j) + (∑ j, linear62 p (marg61 p q (S ∩ T)) j) =
    (∑ j, linear62 p (marg61 p q S) j) + (∑ j, linear62 p (marg61 p q T) j) := by
  rw [← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  rw [linear_single62 hp cq hq (S ∪ T) j,linear_single62 hp cq hq (S ∩ T) j,
    linear_single62 hp cq hq S j,linear_single62 hp cq hq T j]
  by_cases hs : j ∈ S <;> by_cases ht : j ∈ T <;> simp [hs,ht,add_comm]

#print axioms linear_cancel62
end Helson
