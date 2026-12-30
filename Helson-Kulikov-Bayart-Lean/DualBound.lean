import CompactDensity

noncomputable section
namespace Helson
open MeasureTheory MvPolynomial
open scoped ComplexConjugate

theorem dual_integrable {n : ℕ} {p κ : ℝ} (hp : 1 < p) (hk : 1 < κ)
    (P : MvPolynomial (Fin n) ℂ) (s : ℝ) :
    Integrable (fun y : Fin n → ℂ =>
      conj (((‖eval y P‖^(κ-2) : ℝ) : ℂ) * eval y P) *
        eval (fun j => (Real.exp (-s) : ℂ) * y j) P) (bergmanLaw n p) := by
  letI := bergman_law_probability n hp
  let f := fun y : Fin n → ℂ => eval y P
  let g := fun y : Fin n → ℂ => eval (fun j => (Real.exp (-s) : ℂ) * y j) P
  have cf : Continuous f := P.continuous_eval
  have cg : Continuous g := P.continuous_eval.comp (by fun_prop :
    Continuous (fun y : Fin n → ℂ => fun j => (Real.exp (-s) : ℂ) * y j))
  have cn : Continuous (fun y => ‖f y‖^(κ-1) * ‖g y‖) :=
    (cf.norm.rpow_const (fun _ => Or.inr (sub_nonneg.mpr hk.le))).mul cg.norm
  obtain ⟨M,hM⟩ := joint_bdd hp cn
  change Integrable (fun y => conj (((‖f y‖^(κ-2) : ℝ) : ℂ) * f y) * g y) (bergmanLaw n p)
  apply (integrable_const M).mono'
  · apply Measurable.aestronglyMeasurable
    have mf := cf.measurable
    have mg := cg.measurable
    exact (Complex.continuous_conj.measurable.comp
      (by fun_prop : Measurable (fun y => ((‖f y‖^(κ-2) : ℝ) : ℂ) * f y))).mul mg
  filter_upwards [hM] with y hy
  rw [norm_mul, RCLike.norm_conj, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
    ← Real.rpow_add_one' (norm_nonneg _) (show κ-2+1 ≠ 0 by linarith),
    show κ-2+1 = κ-1 by ring]
  exact hy

#print axioms dual_integrable
end Helson
