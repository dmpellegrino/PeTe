import MazurPair
noncomputable section
namespace Helson
open MeasureTheory MvPolynomial
variable {n : ℕ} {p κ s : ℝ}

def spinDiff (B : (Fin n → ℂ) → ℂ) (x : PairSpace n) :=
  ‖B x.1 - B (spin x.2 x.1)‖^2

def spinEnergy (p s : ℝ) (B : (Fin n → ℂ) → ℂ) :=
  (∫ x, spinDiff B x ∂paired (bergmanLaw n p) s)/2

def mazurPoly (κ : ℝ) (P : MvPolynomial (Fin n) ℂ) (y : Fin n → ℂ) :=
  mazur κ (eval y P)

theorem mazur_meas (κ : ℝ) (P : MvPolynomial (Fin n) ℂ) : Measurable (mazurPoly κ P) := by
  have h := P.continuous_eval.measurable
  unfold mazurPoly mazur mazurFactor
  fun_prop

theorem spin_integrable_sq (hp : 1 < p) (hs : 0 < s)
    {B : (Fin n → ℂ) → ℂ} (mb : Measurable B)
    (ib : Integrable (fun y => ‖B y‖^2) (bergmanLaw n p)) :
    Integrable (spinDiff B) (paired (bergmanLaw n p) s) := by
  letI := bergman_law_probability n hp
  have hi := ((paired_fst (bergmanLaw n p) hs).integrable_comp ib.aestronglyMeasurable).mpr ib
  have hj := ((bergman_exchange hp hs).integrable_comp hi.aestronglyMeasurable).mpr hi
  have cs : Continuous (fun x : PairSpace n => spin x.2 x.1) := by unfold spin; fun_prop
  apply ((hi.add hj).const_mul 2).mono'
  · exact (((mb.comp measurable_fst).sub (mb.comp cs.measurable)).norm.pow_const 2).aestronglyMeasurable
  filter_upwards with x
  change ‖‖B x.1 - B (spin x.2 x.1)‖^2‖ ≤ 2*(‖B x.1‖^2+‖B (spin x.2 x.1)‖^2)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans
    (by nlinarith [sq_nonneg (‖B x.1‖-‖B (spin x.2 x.1)‖)])

theorem mazur_energy (hp : 1 < p) (hk : 1 < κ) (hu : κ ≤ 2) (hs : 0 < s)
    (P : MvPolynomial (Fin n) ℂ) (hn : ∫ y, polynomialDensity κ P y ∂bergmanLaw n p = 1) :
    0 ≤ 1-(poissonPair p κ P s).re ∧
    1-(poissonPair p κ P s).re ≤ (2/κ)*spinEnergy p s (mazurPoly κ P) := by
  have ib : Integrable (fun y => ‖mazurPoly κ P y‖^2) (bergmanLaw n p) := by
    simp only [mazurPoly,mazur_norm_sq hk]
    exact joint_cont_integrable hp (polynomial_cont hk P)
  have hi := spin_integrable_sq hp hs (mazur_meas κ P) ib
  obtain ⟨hj,he⟩ := dual_drop hp hk hs P hn
  have hT := bergman_exchange (n := n) hp hs
  have ht := (hT.integrable_comp hj.aestronglyMeasurable).mpr hj
  have h := integral_mono (hj.add ht) (hi.const_mul (2/κ)) (by
    intro x
    change dualDrop κ P x + dualDrop κ P (exchangeEquiv n x) ≤ _
    rw [dual_symm hk]
    exact (mazur_point hk hu _ _).2)
  simp only [Pi.add_apply,Pi.mul_apply] at h
  rw [integral_add hj ht,Function.comp_def,hT.integral_comp' (dualDrop κ P),he,integral_const_mul] at h
  refine ⟨sub_nonneg.mpr ((Complex.re_le_norm _).trans (poisson_unit hp hk hu P hn hs)),?_⟩
  unfold spinEnergy
  linarith only [h]

#print axioms spin_integrable_sq
#print axioms mazur_energy
end Helson
