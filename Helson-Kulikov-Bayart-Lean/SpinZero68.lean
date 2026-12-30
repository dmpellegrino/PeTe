import AngleEval68
import AngularZero68
import Rotate68
import FluxPoint68
noncomputable section
namespace Helson
open MvPolynomial Real AddCircle MeasureTheory
open scoped ComplexConjugate
attribute [local instance] Real.fact_zero_lt_one
variable {n : ℕ}

def spinField68 (P : MvPolynomial (Fin n) ℂ) (r ρ : ℝ) (j : Fin n) (t : ℝ)
    (x : Fin n → UnitAddCircle) :=
  spinRate68 (val68 P j t x) (first68 P j t x) (second68 P j t x) ρ (r/2-1)

theorem both_cont68 (P : MvPolynomial (Fin n) ℂ) (r ρ : ℝ) (hρ : 0 < ρ)
    (j : Fin n) (t : ℝ) :
    Continuous (fun x => spin68 (val68 P j t x) (first68 P j t x) ρ (r/2-1)) ∧
    Continuous (spinField68 P r ρ j t) := by
  have hz : Continuous (point67 j t) := (point_cont67 j).comp (continuous_const.prodMk continuous_id)
  have hu := (continuous_apply j).comp hz
  have ha : Continuous (val68 P j t) := P.continuous_eval.comp hz
  have hb : Continuous (first68 P j t) := hu.mul ((pderiv j P).continuous_eval.comp hz)
  have hc : Continuous (second68 P j t) := (hu.pow 2).mul ((pderiv j (pderiv j P)).continuous_eval.comp hz)
  have hv (s : ℝ) : Continuous (fun x => (‖val68 P j t x‖^2 + ρ)^s) :=
    ((ha.norm.pow 2).add continuous_const).rpow_const (fun _ => Or.inl
      (add_pos_of_nonneg_of_pos (sq_nonneg _) hρ).ne')
  have hab := (Complex.continuous_conj.comp ha).mul hb
  have hac := (Complex.continuous_conj.comp ha).mul hc
  have hi := Complex.continuous_im.comp hab
  exact ⟨(hv _).mul hi, ((hv _).mul ((((hb.norm.pow 2).neg).add
    (Complex.continuous_re.comp hab)).add (Complex.continuous_re.comp hac))).sub
      ((continuous_const.mul (hv _)).mul (hi.pow 2))⟩

theorem spin_cont68 (P : MvPolynomial (Fin n) ℂ) (r ρ : ℝ) (hρ : 0 < ρ)
    (j : Fin n) (t : ℝ) : Continuous (spinField68 P r ρ j t) :=
  (both_cont68 P r ρ hρ j t).2

theorem spin_zero68 (P : MvPolynomial (Fin n) ℂ) (r ρ : ℝ) (hρ : 0 < ρ)
    (j : Fin n) (t : ℝ) : (∫ x, spinField68 P r ρ j t x ∂torusLaw67 n) = 0 := by
  have hc := both_cont68 P r ρ hρ j t
  apply (mul_eq_zero.mp (show (2*π)*(∫ x, spinField68 P r ρ j t x ∂torusLaw67 n) = 0 from ?_)).resolve_left
    (by positivity : (2:ℝ)*π ≠ 0)
  rw [← integral_const_mul]
  apply angular_zero68 j _ _ hc.1 (continuous_const.mul hc.2)
  intro x
  let z := fun s : ℝ => x + Pi.single j (s : UnitAddCircle)
  let A := fun s => val68 P j t (z s)
  let B := fun s => first68 P j t (z s)
  let C := second68 P j t x
  have hz : z 0 = x := by simp [z]
  have ha : HasDerivAt A (↑(2*π : ℝ)*Complex.I*B 0) 0 := by
    unfold B
    rw [hz]
    exact angle_eval68 P j t x
  have hb : HasDerivAt B (↑(2*π : ℝ)*Complex.I*(B 0+C)) 0 := by
    have he := angle_eval68 (X j) j t x
    simp only [eval_X,pderiv_X_self,map_one,mul_one] at he
    unfold B
    rw [hz]
    convert he.mul (angle_eval68 (pderiv j P) j t x) using 1
    unfold first68 C second68
    rw [show x + Pi.single j ((0:ℝ) : UnitAddCircle) = x from hz]
    ring
  have h := spin_deriv68 A B C ρ (r/2-1) (2*π) hρ ha hb
  unfold A B at h
  rw [hz] at h
  exact h

#print axioms spin_zero68
end Helson
