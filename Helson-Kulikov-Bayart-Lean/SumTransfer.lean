import FullTest
noncomputable section
namespace Helson
open Real MeasureTheory
open scoped Classical
variable {n : ℕ} {p R : ℝ} {g : Fin n → ℂ → ℝ} {w : Fin n → ℂ}
    {q : (Fin n → ℂ) → ℝ}

theorem coord_transfer (hm : HasMarginals p q g) (mq : Measurable q) (hq : ∀ y, 0 ≤ q y)
    (mg : ∀ j, Measurable (g j)) (hg : ∀ j z, 0 ≤ g j z)
    (f : Fin n → ℂ → ℝ) (mf : ∀ j, Measurable (f j))
    (hi : ∀ j, Integrable (fun z => g j z * f j z) (bergman p)) :
    Integrable (fun y => q y * coordSum f y) (bergmanLaw n p) ∧
    (∫ y, q y * coordSum f y ∂bergmanLaw n p) =
      ∑ j, ∫ z, g j z * f j z ∂bergman p := by
  have ht (j) := density_transfer (measurable_pi_apply j) (hm j) mq hq (mg j) (hg j)
    (f j) (mf j) (hi j)
  have h (j) (_ : j ∈ Finset.univ) :
      Integrable (fun y => q y * f j (y j)) (bergmanLaw n p) := (ht j).1
  simp only [coordSum,Finset.mul_sum]
  exact ⟨integrable_finset_sum _ h, (integral_finset_sum _ h).trans
    (Finset.sum_congr rfl fun j _ => (ht j).2)⟩

theorem parts_meas (p R : ℝ) (mg : ∀ j, Measurable (g j)) (w : Fin n → ℂ) (j : Fin n) :
    Measurable (parts p R g w j) := by
  have mj := mg j
  unfold parts testPart jac
  apply Measurable.add
  · by_cases h : R < diskK w j <;> simp only [h,if_true,if_false] <;> fun_prop
  · apply Measurable.ite (escape_meas p (mg j) _ _)
    · unfold radialTest
      fun_prop
    · exact measurable_const

theorem costs_meas (p R : ℝ) (mg : ∀ j, Measurable (g j)) (w : Fin n → ℂ) (j : Fin n) :
    Measurable (costs p R g w j) := by
  have mj := mg j
  unfold costs testCost jac
  apply Measurable.ite (escape_meas p (mg j) _ _)
  · unfold diskV
    fun_prop
  · by_cases h : R < diskK w j <;> simp only [h,if_true,if_false] <;> fun_prop

#print axioms coord_transfer
end Helson
