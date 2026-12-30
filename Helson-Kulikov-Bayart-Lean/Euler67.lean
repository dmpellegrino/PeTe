import SliceBound65
noncomputable section
namespace Helson
open MeasureTheory MvPolynomial Real AddCircle
open scoped ComplexConjugate
attribute [local instance] Real.fact_zero_lt_one
variable {n m : ℕ} {P : MvPolynomial (Fin n) ℂ}

theorem edge67 (P : MvPolynomial (Fin n) ℂ) (j : Fin n) :
    radialNorm65 P j 1 = fun x => ‖eval (fun i => unit64 (x i)) P‖^2 := by
  funext x
  have e := Function.update_eq_self j (fun i => unit64 (x i))
  simp only [radialNorm65,sqrt_one,Complex.ofReal_one,one_mul,e]

theorem euler67 (hm : P.IsHomogeneous m) (r ρ : ℝ) (hρ : 0 < ρ) :
    (∑ j, ∫ x : Fin n → UnitAddCircle, boundaryTerm P r ρ j
      (Function.update (fun i => unit64 (x i)) j ((↑(√(1:ℝ)):ℂ)*unit64 (x j)))
        ∂Measure.pi (fun _ => haarAddCircle)) =
      2*r*m*(∫ x : Fin n → UnitAddCircle,
        (‖eval (fun i => unit64 (x i)) P‖^2+ρ)^(r/2-1)*‖eval (fun i => unit64 (x i)) P‖^2
        ∂Measure.pi (fun _ => haarAddCircle)) := by
  have hu : Continuous unit64 := (fourier 1).continuous
  have hz : Continuous (fun x : Fin n → UnitAddCircle => fun i => unit64 (x i)) :=
    continuous_pi fun i => hu.comp (continuous_apply i)
  refine Eq.trans ?_ (euler_compact _ hm r hρ _ hz)
  apply Finset.sum_congr rfl
  intro j _
  apply integral_congr_ae
  filter_upwards with x
  have e := Function.update_eq_self j (fun i => unit64 (x i))
  simp only [sqrt_one,Complex.ofReal_one,one_mul,e]

#print axioms euler67
#print axioms edge67
end Helson
