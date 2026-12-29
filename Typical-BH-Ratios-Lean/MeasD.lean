import UpperRatioD
namespace TypicalBH
open MeasureTheory
theorem measurableRealSupD {m n : ℕ} :
    Measurable (realSupD (m := m) (n := n)) := by
  apply LowerSemicontinuous.measurable
  apply lowerSemicontinuous_ciSup (f := fun x a => |realPolyD a x|)
  · intro a
    have h : Continuous (realPolyD a) := by unfold realPolyD; fun_prop
    exact (isCompact_range h.abs).bddAbove
  · intro x
    apply Continuous.lowerSemicontinuous
    unfold realPolyD
    fun_prop

theorem measurableRatioD {m n : ℕ} :
    Measurable (realRatioD (m := m) (n := n)) := by
  unfold realRatioD
  exact Measurable.div (by fun_prop) measurableRealSupD
#print axioms measurableRealSupD
#print axioms measurableRatioD
end TypicalBH
