import IncrementsC
import MaximumC
namespace TypicalBH
open MeasureTheory Real Radial Torus
noncomputable section
variable {n m : ℕ}

abbrev BoxC (n : ℕ) := Fin n → Set.Icc (0:ℝ) (2*π)

def anglesC (θ : BoxC n) := Fin.snoc (α := fun _ => ℝ) (fun j => (θ j).val) 0

lemma continuousAnglesC : Continuous (anglesC (n := n)) := by
  apply continuous_pi
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [anglesC]; exact continuous_const
  · simp [anglesC]
    fun_prop

def boxField (θ : BoxC n) (a : Coeff (full m (n+1))) := fieldC (anglesC θ) a

def boxLp (m : ℕ) (θ : BoxC n) :=
  processLp (full m (n+1)) (weightsC m (anglesC θ))

theorem continuousBoxLp (m n : ℕ) : Continuous (boxLp (n := n) m) := by
  apply (continuousProcessLp _).comp
  have hw : Continuous (weightsC (n := n+1) m) := by
    unfold weightsC phaseC
    fun_prop
  exact hw.comp continuousAnglesC

theorem boxRepresentative (m : ℕ) (θ : BoxC n) :
    boxLp m θ =ᵐ[gaussian (Coeff (full m (n+1)))] (fun a => boxField θ a) :=
  (linearMemC _ _).coeFn_toLp

theorem boxContinuous (a : Coeff (full m (n+1))) :
    Continuous (fun θ : BoxC n => boxField θ a) :=
  (continuousFieldC a).comp continuousAnglesC

theorem boxLinear (θ : BoxC n) (a b : Coeff (full m (n+1))) (c : ℂ) :
    boxField θ (c • a + b) = c * boxField θ a + boxField θ b :=
  fieldLinearC _ _ _ _

theorem boxSup (a : Coeff (full m (n+1))) :
    (⨆ θ : BoxC n, ‖boxField θ a‖) =
      supDisc (full m (n+1)) (coeffs a) / √((full m (n+1)).card:ℝ) := by
  rw [supBoundary, fullAngularSup, div_eq_inv_mul, Real.mul_iSup_of_nonneg (by positivity)]
  apply iSup_congr
  intro θ
  rw [boxField, fieldNormC, anglesC, phaseSnoc, div_eq_inv_mul]

theorem boxUnit (m : ℕ) (θ : BoxC n) :
    (∫ a : Coeff (full m (n+1)), ‖boxField θ a‖^2 ∂gaussian (Coeff (full m (n+1)))) = 1 :=
  fieldUnitC m _

theorem boxIncrement (m : ℕ) (θ φ : BoxC n) :
    (∫ a : Coeff (full m (n+1)), ‖boxField θ a - boxField φ a‖^2
      ∂gaussian (Coeff (full m (n+1)))) ≤
    (m:ℝ)*(m+↑(n+1:ℕ))/(↑(n+1:ℕ)*(↑(n+1:ℕ)+1):ℝ) *
      ∑ j, ((θ j).val - (φ j).val)^2 := by
  refine (fieldIncrementC m (anglesC θ) (anglesC φ)).trans_eq ?_
  rw [Fin.sum_univ_castSucc]
  simp [anglesC]

#print axioms continuousBoxLp
#print axioms boxRepresentative
#print axioms boxContinuous
#print axioms boxLinear
#print axioms boxSup
#print axioms boxUnit
#print axioms boxIncrement
end
end TypicalBH

