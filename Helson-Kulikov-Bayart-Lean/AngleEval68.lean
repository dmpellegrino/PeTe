import Upper67
noncomputable section
namespace Helson
open MvPolynomial Real MeasureTheory AddCircle
attribute [local instance] Real.fact_zero_lt_one
variable {n : ℕ}

theorem unit_angle68 (u : UnitAddCircle) :
    HasDerivAt (fun s : ℝ => unit64 (u + (s : UnitAddCircle)))
      (↑(2*Real.pi : ℝ) * Complex.I * unit64 u) 0 := by
  have e (s : ℝ) : unit64 (u + (s : UnitAddCircle)) =
      unit64 u * Complex.exp ((↑(2*π : ℝ) * Complex.I) * (s : ℂ)) := by
    have h := angle_char 1 (2*π*s)
    rw [anglePoint,mul_div_cancel_left₀ _ (by positivity : 2*π ≠ 0),Int.cast_one,one_mul,
      Complex.ofReal_mul] at h
    rw [show ↑(2*π : ℝ) * Complex.I * (s:ℂ) = ↑(2*π : ℝ) * (s:ℂ) * Complex.I by ring,← h]
    simp only [unit64,fourier_apply,zsmul_add,toCircle_add,Circle.coe_mul]
  simp_rw [e]
  convert (((hasDerivAt_id' (0:ℝ)).ofReal_comp.const_mul
    ((↑(2*π : ℝ):ℂ) * Complex.I)).cexp.const_mul (unit64 u)) using 1
  simp
  <;> ring

theorem angle_eval68 (P : MvPolynomial (Fin n) ℂ) (j : Fin n) (t : ℝ) (x : Fin n → UnitAddCircle) :
    HasDerivAt (fun s : ℝ => eval (point67 j t (x + Pi.single j (s : UnitAddCircle))) P)
      (↑(2*Real.pi : ℝ) * Complex.I * (point67 j t x j * eval (point67 j t x) (pderiv j P))) 0 := by
  have hv (k : Fin n) : HasDerivAt (fun s : ℝ => point67 j t (x + Pi.single j (s : UnitAddCircle)) k)
      (↑(2*Real.pi : ℝ) * Complex.I * (point67 j t x j * eval (point67 j t x) (pderiv j (X k)))) 0 := by
    by_cases h : k = j
    · subst k
      simp only [point67,Function.update_self,pderiv_X_self,map_one,mul_one,Pi.add_apply,Pi.single_eq_same]
      convert (unit_angle68 (x j)).const_mul (↑(√t):ℂ) using 1
      ring
    · simp only [point67,Function.update_of_ne h,pderiv_X,Pi.single_eq_of_ne h,map_zero,mul_zero,
        Pi.add_apply,add_zero]
      exact hasDerivAt_const _ _
  induction P using MvPolynomial.induction_on with
  | C c => simp only [eval_C,pderiv_C,map_zero,mul_zero]; exact hasDerivAt_const _ _
  | add P Q hP hQ =>
    simp only [map_add,mul_add]
    exact hP.add hQ
  | mul_X P k hP =>
    simp only [pderiv_mul,map_add,map_mul,eval_X]
    convert hP.mul (hv k) using 1
    simp only [AddCircle.coe_zero,Pi.single_zero,add_zero]
    ring

#print axioms angle_eval68
end Helson
