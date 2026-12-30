import MazurEnergy
noncomputable section
namespace Helson
open MeasureTheory Real
open scoped ENNReal

theorem angle_parameter {α : Type*} [MeasurableSpace α] {n : ℕ}
    (s : α → ℝ) (ms : Measurable s) (hs : ∀ x, 0 < s x)
    (F : α → (Fin n → ℝ) → ℝ≥0∞) (mf : Measurable F.uncurry) :
    Measurable fun x => ∫⁻ t, F x t ∂angleLaw n (s x) := by
  induction n with
  | zero =>
    have h : (fun x => ∫⁻ t, F x t ∂angleLaw 0 (s x)) = fun x => F x 0 := by
      funext x
      letI := angle_law_probability 0 (hs x)
      have e : F x = fun _ => F x 0 := funext fun t => congrArg (F x) (Subsingleton.elim t 0)
      conv => lhs; rw [e]
      simp
    rw [h]
    exact mf.comp (measurable_id.prodMk measurable_const)
  | succ n ih =>
    let G := fun x (u : Fin n → ℝ) => ∫⁻ t, F x (Fin.cons t u) ∂angleMeasure (s x)
    have he (x) : (∫⁻ t, F x t ∂angleLaw (n+1) (s x)) =
        ∫⁻ u, G x u ∂angleLaw n (s x) := by
      letI := angle_probability (hs x)
      letI := angle_law_probability n (hs x)
      have m : Measurable (F x) := mf.comp (measurable_const.prodMk measurable_id)
      have h := angle_cons (hs x) n
      rw [← h.lintegral_comp m]
      exact lintegral_prod_symm _ (m.comp h.measurable).aemeasurable
    simp_rw [he]
    apply ih G
    let μ := (volume : Measure ℝ).restrict (Set.Icc (-π) π)
    let D := fun (v : α × (Fin n → ℝ)) (t : ℝ) =>
      ENNReal.ofReal (poissonDensity (s v.1) t) * F v.1 (Fin.cons t v.2)
    have md : Measurable D.uncurry := by
      have m : Measurable (fun z : (α × (Fin n → ℝ)) × ℝ =>
          (Fin.cons z.2 z.1.2 : Fin (n+1) → ℝ)) := by
        apply measurable_pi_lambda
        intro i
        cases i using Fin.cases with
        | zero => simpa using (measurable_snd : Measurable (fun z : (α × (Fin n → ℝ)) × ℝ => z.2))
        | succ j => simp only [Fin.cons_succ]; fun_prop
      unfold Function.uncurry D
      apply Measurable.mul _ (mf.comp ((measurable_fst.comp measurable_fst).prodMk m))
      unfold poissonDensity
      fun_prop
    suffices eq : G.uncurry = (fun v => ∫⁻ t, D v t ∂μ) by rw [eq]; exact md.lintegral_prod_right
    funext v
    have h : Measurable (fun t : ℝ => (Fin.cons t v.2 : Fin (n+1) → ℝ)) := by
      apply measurable_pi_lambda
      intro i
      cases i using Fin.cases <;> simp <;> fun_prop
    exact (lintegral_withDensity_eq_lintegral_mul μ
      (poisson_cont (hs v.1)).measurable.ennreal_ofReal
      (mf.comp (measurable_const.prodMk h)))

#print axioms angle_parameter
end Helson
