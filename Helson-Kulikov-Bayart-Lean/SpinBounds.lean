import PolynomialData

noncomputable section
namespace Helson
open MeasureTheory

variable {n : ℕ} {s : ℝ}

theorem spin_norm_le (t : Fin n → ℝ) (y : Fin n → ℂ) : ‖spin t y‖ ≤ ‖y‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
  intro i
  change ‖turn (t i) (y i)‖ ≤ _
  rw [turn_norm]
  exact norm_le_pi_norm y i

theorem spin_bound (F : (Fin n → ℂ) → ℝ) (cF : Continuous F) (y : Fin n → ℂ) :
    ∃ C : ℝ, ∀ t, ‖F (spin t y)‖ ≤ C := by
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0 : Fin n → ℂ) ‖y‖).bddAbove_image cF.norm.continuousOn
  exact ⟨C, fun t => hC ⟨spin t y, by simpa [Metric.mem_closedBall] using spin_norm_le t y, rfl⟩⟩

theorem spin_integrable (hs : 0 < s) (F : (Fin n → ℂ) → ℝ) (cF : Continuous F)
    (y : Fin n → ℂ) : Integrable (fun t => F (spin t y)) (angleLaw n s) := by
  letI := angle_law_probability n hs
  obtain ⟨C,hC⟩ := spin_bound F cF y
  exact (integrable_const C).mono' (cF.comp (by unfold spin; fun_prop :
    Continuous (fun t => spin t y))).aestronglyMeasurable (Filter.Eventually.of_forall hC)

theorem spin_add (t u : Fin n → ℝ) (y : Fin n → ℂ) : spin (t+u) y = spin u (spin t y) := by
  funext i
  simp only [spin, Pi.add_apply, Complex.ofReal_add, add_mul, Complex.exp_add]
  ring

#print axioms spin_norm_le
#print axioms spin_bound
#print axioms spin_integrable
#print axioms spin_add
end Helson
