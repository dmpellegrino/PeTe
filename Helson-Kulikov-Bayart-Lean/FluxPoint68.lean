import Upper67
noncomputable section
namespace Helson
open MvPolynomial Real AddCircle
open scoped ComplexConjugate RealInnerProductSpace
attribute [local instance] Real.fact_zero_lt_one
variable {n : ℕ}

def val68 (P : MvPolynomial (Fin n) ℂ) (j : Fin n) (t : ℝ) (x : Fin n → UnitAddCircle) :=
  eval (point67 j t x) P

def first68 (P : MvPolynomial (Fin n) ℂ) (j : Fin n) (t : ℝ) (x : Fin n → UnitAddCircle) :=
  point67 j t x j * eval (point67 j t x) (pderiv j P)

def second68 (P : MvPolynomial (Fin n) ℂ) (j : Fin n) (t : ℝ) (x : Fin n → UnitAddCircle) :=
  point67 j t x j ^ 2 * eval (point67 j t x) (pderiv j (pderiv j P))

def fluxRate68 (P : MvPolynomial (Fin n) ℂ) (r ρ : ℝ) (j : Fin n) (t : ℝ)
    (x : Fin n → UnitAddCircle) :=
  let A := val68 P j t x
  let B := first68 P j t x
  let C := second68 P j t x
  let U := radialNorm65 P j t x + ρ
  let H := cross67 P j t x
  2*r*((r/2-1)*U^(r/2-1-1)*(H/t)*H + U^(r/2-1)*((‖B‖^2 + H + (conj A*C).re)/(2*t)))

theorem first_deriv68 (P : MvPolynomial (Fin n) ℂ) (j : Fin n)
    (x : Fin n → UnitAddCircle) (t : ℝ) (ht : 0 < t) :
    HasDerivAt (fun s => first68 P j s x)
      ((2*t)⁻¹ • (first68 P j t x + second68 P j t x)) t := by
  have hz := point_deriv67 (X j) j x ht
  simp only [eval_X,pderiv_X_self,map_one,mul_one] at hz
  convert hz.mul (point_deriv67 (pderiv j P) j x ht) using 1
  rw [Complex.real_smul]
  unfold first68 second68
  ring

theorem cross_deriv68 (P : MvPolynomial (Fin n) ℂ) (j : Fin n)
    (x : Fin n → UnitAddCircle) (t : ℝ) (ht : 0 < t) :
    HasDerivAt (fun s => cross67 P j s x)
      ((‖first68 P j t x‖^2 + cross67 P j t x +
        (conj (val68 P j t x)*second68 P j t x).re)/(2*t)) t := by
  have ha : HasDerivAt (fun s => val68 P j s x) ((2*t)⁻¹ • first68 P j t x) t := by
    rw [Complex.real_smul]
    exact point_deriv67 P j x ht
  have hi (u v : ℂ) : ⟪u,v⟫ = (conj u*v).re := by
    rw [real_inner_eq_re_inner ℂ,RCLike.inner_apply']
    rfl
  have he (s) : cross67 P j s x = ⟪val68 P j s x,first68 P j s x⟫ := (hi _ _).symm
  simp_rw [he]
  convert ha.inner ℝ (first_deriv68 P j x t ht) using 1
  rw [real_inner_smul_right,real_inner_smul_left,real_inner_self_eq_norm_sq,inner_add_right,
    hi _ (second68 _ _ _ _)]
  ring

theorem flux_point68 (P : MvPolynomial (Fin n) ℂ) (r ρ : ℝ) (hρ : 0 < ρ)
    (j : Fin n) (x : Fin n → UnitAddCircle) (t : ℝ) (ht : 0 < t) :
    HasDerivAt (fun s => 2*r*(radialNorm65 P j s x + ρ)^(r/2-1)*cross67 P j s x)
      (fluxRate68 P r ρ j t x) t := by
  have h := ((radial_deriv67 P j x ht).add_const ρ).rpow_const (p := r/2-1)
    (Or.inl (add_pos_of_nonneg_of_pos (show 0 ≤ radialNorm65 P j t x from sq_nonneg _) hρ).ne')
  convert (h.const_mul (2*r)).mul (cross_deriv68 P j x t ht) using 1
  unfold fluxRate68
  ring

#print axioms flux_point68
end Helson
