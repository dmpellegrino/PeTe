import PointWitness
import AngleSplit
import PoissonReproduce

noncomputable section
namespace Helson
open MeasureTheory

variable {s a : ℝ}

theorem poisson_single (hs : 0 < s) (ha : 0 < a)
    (Q : Polynomial ℂ) :
    ‖Q.eval (Real.exp (-s) : ℂ)‖^a ≤
      ∫ t, ‖Q.eval (Complex.exp (t * Complex.I))‖^a ∂angleMeasure s := by
  have hv : ‖(Real.exp (-s) : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_lt_one_iff.mpr (by linarith)
  obtain ⟨G,dG,hG,eG⟩ := point_witness ha Q hv
  rw [← poisson_reproduce hs G dG] at hG
  refine hG.trans ((norm_integral_le_integral_norm _).trans_eq ?_)
  apply integral_congr_ae
  filter_upwards with t
  exact eG _ (Complex.norm_exp_ofReal_mul_I _)

theorem poisson_submean {n : ℕ} (hs : 0 < s) (ha : 0 < a)
    (P : MvPolynomial (Fin n) ℂ) (y : Fin n → ℂ) :
    ‖radialEval P s y‖^a ≤ ∫ t, ‖MvPolynomial.eval (spin t y) P‖^a ∂angleLaw n s := by
  induction n with
  | zero =>
    letI := angle_law_probability 0 hs
    have he (t : Fin 0 → ℝ) : spin t y = fun j => (Real.exp (-s) : ℂ) * y j := Subsingleton.elim _ _
    simp [he, radialEval]
  | succ n ih =>
    let v : ℂ := Real.exp (-s)
    let b : Fin n → ℂ := fun j => y j.succ
    obtain ⟨R,hR⟩ := exists_fiber P (v * y 0)
    have he : radialEval P s y = radialEval R s b := by
      unfold radialEval
      rw [← hR]
      apply congrArg (fun x => MvPolynomial.eval x P)
      funext i
      cases i using Fin.cases <;> simp [v,b]
    have cont {m : ℕ} (Q : MvPolynomial (Fin m) ℂ) :
        Continuous (fun x => ‖MvPolynomial.eval x Q‖^a) :=
      Q.continuous_eval.norm.rpow_const fun _ => Or.inr ha.le
    have hi := spin_integrable hs _ (cont P) y
    obtain ⟨hint,hsplit⟩ := angle_split hs _ hi
    rw [he,hsplit]
    refine (ih R b).trans (integral_mono (spin_integrable hs _ (cont R) b) hint ?_)
    intro u
    obtain ⟨Q,hQ⟩ := exists_head_poly P (y 0) (spin u b)
    change ‖MvPolynomial.eval (spin u b) R‖^a ≤
      ∫ t, ‖MvPolynomial.eval (spin (Fin.cons t u) y) P‖^a ∂angleMeasure s
    rw [← hR, hQ v]
    refine (poisson_single hs ha Q).trans_eq ?_
    apply integral_congr_ae
    filter_upwards with t
    simp only [spin_cons, ← hQ, b]

#print axioms poisson_single
#print axioms poisson_submean
end Helson
