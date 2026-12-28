import RosWeightedProjectionMoment
open Finset
namespace RosWeighted
noncomputable section
variable {I X : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X] [Nonempty X]

theorem complex_row_characteristic (v : I → X → ℂ) (s : X) (t : ℂ)
    (p a V P : ℝ) (hp : 2 < p) (ha : 0 < a) (ha1 : a ≤ 1)
    (hV : V = ∑ i, finiteMean (fun x => ‖v i x‖^2))
    (hP : P = ∑ i, finiteMean (fun x => ‖v i x‖^p)) :
    ‖(∑ ω : PhaseSpace I X, Complex.exp ((((t*phaseRow v ω s).re:ℝ):ℂ)*Complex.I))/
      (Fintype.card (PhaseSpace I X):ℂ) - (Real.exp (-‖t‖^2*V/4):ℂ)‖ ≤
      (5/4)*a^2*(‖t‖^2/2*V)+(3+(‖t‖^2/2*V)/4)*a^(2-p)*(‖t‖^p*P) := by
  classical
  let u : I → X × Fin 4 → ℝ := fun i x => (phaseScalar x.2*(t*v i x.1)).re
  let τ : Equiv.Perm (X × Fin 4) := (Equiv.refl X).prodCongr phaseNeg
  let P' := ∑ i, finiteMean (fun x => |u i x|^p)
  have hV' : ‖t‖^2/2*V = ∑ i, finiteMean (fun x => (u i x)^2) := by
    rw [hV,mul_sum]
    apply sum_congr rfl
    intro i hi
    exact (complex_projection_variance (v i) t).symm
  have hP' : P' ≤ ‖t‖^p*P := by
    rw [hP,mul_sum]
    exact sum_le_sum fun i _ => complex_projection_pmoment (v i) t p (by linarith)
  have hτ : ∀ i x, u i (τ x) = -u i x := by
    intro i x
    change (phaseScalar (phaseNeg x.2)*(t*v i x.1)).re = -(phaseScalar x.2*(t*v i x.1)).re
    rw [phaseNeg_scalar,neg_mul,Complex.neg_re]
  have h := row_characteristic_approx_all s u τ hτ p a (‖t‖^2/2*V) P' hp ha ha1 hV' rfl
  have he (ω : PhaseSpace I X) : ∑ i, u i (rowDraw s ω i) = (t*phaseRow v ω s).re := by
    unfold phaseRow
    rw [mul_sum,Complex.re_sum]
    apply sum_congr rfl
    intro i hi
    change (phaseScalar (ω.2 (i,s))*(t*v i (ω.1 i s))).re = (t*(phaseScalar (ω.2 (i,s))*v i (ω.1 i s))).re
    rw [mul_left_comm]
  simp_rw [he,show -(‖t‖^2/2*V)/2 = -‖t‖^2*V/4 by ring] at h
  refine h.trans ?_
  have hV0 : 0 ≤ V := by rw [hV]; exact sum_nonneg fun i _ => finiteMean_nonneg _ (fun x => sq_nonneg _)
  have hcoef : 0 ≤ (3+(‖t‖^2/2*V)/4)*a^(2-p) := by positivity
  exact add_le_add_left (mul_le_mul_of_nonneg_left hP' hcoef) _

theorem real_row_characteristic (v : I → X → ℝ) (s : X) (t : ℝ)
    (p a V P : ℝ) (hp : 2 < p) (ha : 0 < a) (ha1 : a ≤ 1)
    (hV : V = ∑ i, finiteMean (fun x => (v i x)^2))
    (hP : P = ∑ i, finiteMean (fun x => |v i x|^p)) :
    ‖(∑ ω : RealPhaseSpace I X, Complex.exp (((t*realPhaseRow v ω s:ℝ):ℂ)*Complex.I))/
      (Fintype.card (RealPhaseSpace I X):ℂ) - (Real.exp (-t^2*V/2):ℂ)‖ ≤
      (5/4)*a^2*(t^2*V)+(3+(t^2*V)/4)*a^(2-p)*(|t|^p*P) := by
  classical
  let u : I → X × Fin 2 → ℝ := fun i x => realSign x.2*(t*v i x.1)
  let τ : Equiv.Perm (X × Fin 2) := (Equiv.refl X).prodCongr (Equiv.swap 0 1)
  let P' := ∑ i, finiteMean (fun x => |u i x|^p)
  have hV' : t^2*V = ∑ i, finiteMean (fun x => (u i x)^2) := by
    rw [hV,mul_sum]
    apply sum_congr rfl
    intro i hi
    exact (real_projection_variance (v i) t).symm
  have hP' : P' ≤ |t|^p*P := by
    rw [hP,mul_sum]
    exact sum_le_sum fun i _ => real_projection_pmoment (v i) t p (by linarith)
  have hτ : ∀ i x, u i (τ x) = -u i x := by
    intro i x
    change realSign (Equiv.swap 0 1 x.2)*(t*v i x.1) = -(realSign x.2*(t*v i x.1))
    rw [realSign_neg,neg_mul]
  have h := row_characteristic_approx_all s u τ hτ p a (t^2*V) P' hp ha ha1 hV' rfl
  have he (ω : RealPhaseSpace I X) : ∑ i, u i (rowDraw s ω i) = t*realPhaseRow v ω s := by
    unfold realPhaseRow
    rw [mul_sum]
    apply sum_congr rfl
    intro i hi
    change realSign (ω.2 (i,s))*(t*v i (ω.1 i s)) = t*(realSign (ω.2 (i,s))*v i (ω.1 i s))
    ring
  simp_rw [he,show -(t^2*V)/2 = -t^2*V/2 by ring] at h
  refine h.trans ?_
  have hV0 : 0 ≤ V := by rw [hV]; exact sum_nonneg fun i _ => finiteMean_nonneg _ (fun x => sq_nonneg _)
  have hcoef : 0 ≤ (3+(t^2*V)/4)*a^(2-p) := by positivity
  exact add_le_add_left (mul_le_mul_of_nonneg_left hP' hcoef) _

#print axioms complex_row_characteristic
#print axioms real_row_characteristic
end
end RosWeighted
