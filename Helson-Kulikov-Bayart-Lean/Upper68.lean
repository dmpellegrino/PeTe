import FluxIntegral68
import SpinZero68
noncomputable section
namespace Helson
open MeasureTheory Real MvPolynomial AddCircle
attribute [local instance] Real.fact_zero_lt_one
variable {n m : ℕ} {r : ℝ}

theorem first_sq68 (P : MvPolynomial (Fin n) ℂ) (j : Fin n)
    (t : ℝ) (ht : 0 < t) (x : Fin n → UnitAddCircle) :
    ‖first68 P j t x‖^2 = t*radialNorm65 (pderiv j P) j t x := by
  have h : ‖point67 j t x j‖^2 = t := by
    rw [point67,Function.update_self,norm_mul,norm_unit64,mul_one,
      Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sqrt_nonneg _),sq_sqrt ht.le]
  rw [first68,norm_mul,mul_pow,h]
  rfl

theorem section_cont68 {X : Type*} [TopologicalSpace X] (f : ℝ → X → ℝ)
    (h : Continuous f.uncurry) (t : ℝ) : Continuous (f t) :=
  h.comp (continuous_const.prodMk continuous_id)

set_option maxHeartbeats 600000 in
theorem flux_energy68 (P : MvPolynomial (Fin n) ℂ) (r ρ : ℝ) (hp : 0 < ρ)
    (j : Fin n) (t : ℝ) (ht : 0 < t) :
    HasDerivAt (flux67 P r ρ j) (energy (torusLaw67 n) r ρ (radialNorm65 P)
      (fun i => radialNorm65 (pderiv i P) i) j t) t := by
  let E := fun x => 2*r * (radialNorm65 P j t x + ρ)^(r/2-2) *
    (ρ+r/2*radialNorm65 P j t x) * radialNorm65 (pderiv j P) j t x
  have c (Q : MvPolynomial (Fin n) ℂ) : Continuous (radialNorm65 Q j t) :=
    section_cont68 (radialNorm65 Q j) (radial_cont67 Q j) t
  have ce : Continuous E :=
    (( (continuous_const (y := 2*r)).mul (((c P).add (continuous_const (y := ρ))).rpow_const (p := r/2-2)
      (fun _ => Or.inl (add_pos_of_nonneg_of_pos (sq_nonneg _) hp).ne'))).mul
      ((continuous_const (y := ρ)).add ((continuous_const (y := r/2)).mul (c P)))).mul (c (pderiv j P))
  have h : fluxRate68 P r ρ j t = fun x => E x + r/t*spinField68 P r ρ j t x := by
    funext x
    exact spin_identity68 (val68 P j t x) (first68 P j t x) (second68 P j t x)
      r ρ t _ hp ht (first_sq68 P j t ht x)
  have hd := flux_integral68 P r ρ hp j t ht
  have ci := (continuous_const (y := r/t)).mul (spin_cont68 P r ρ hp j t)
  rw [h,integral_add (ce.integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact)
    (ci.integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact),
    integral_const_mul,spin_zero68 P r ρ hp j t,mul_zero,add_zero] at hd
  exact hd

theorem upper68 (hr : 1 ≤ r) (hu : r < 2) (hm0 : 0 < m)
    (P : MvPolynomial (Fin n) ℂ) (hm : P.IsHomogeneous m) :
    (∑ j ∈ P.support, coeffMass64 (2/r-1) P j) ≤
      upperConstant64 * (haarMass64 r P)^(2/r) / (m:ℝ)^((2/r-1)/2) :=
  upper_of_flux67 hr hu hm0 hm fun ρ hp j t ht => flux_energy68 P r ρ hp j t ht.1
#print axioms flux_energy68
#print axioms upper68
end Helson
