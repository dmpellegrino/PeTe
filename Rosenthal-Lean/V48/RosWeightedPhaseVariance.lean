import RosWeightedRowVariance
open Finset
namespace RosWeighted
noncomputable section
variable {I X : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X] [Nonempty X]

def phaseNeg : Equiv.Perm (Fin 4) :=
  (Equiv.swap 0 1).trans (Equiv.swap 2 3)

theorem phaseNeg_scalar (q : Fin 4) : phaseScalar (phaseNeg q) = -phaseScalar q := by
  fin_cases q
  · change phaseScalar (phaseNeg (0:Fin 4)) = -phaseScalar (0:Fin 4)
    rw [show phaseNeg 0 = 1 by decide]; norm_num [phaseScalar]
  · change phaseScalar (phaseNeg (1:Fin 4)) = -phaseScalar (1:Fin 4)
    rw [show phaseNeg 1 = 0 by decide]; norm_num [phaseScalar]
  · change phaseScalar (phaseNeg (2:Fin 4)) = -phaseScalar (2:Fin 4)
    rw [show phaseNeg 2 = 3 by decide]; change Complex.I = -(-Complex.I); simp
  · change phaseScalar (phaseNeg (3:Fin 4)) = -phaseScalar (3:Fin 4)
    rw [show phaseNeg 3 = 2 by decide]; change -Complex.I = -Complex.I; rfl

theorem realSign_neg (q : Fin 2) : realSign (Equiv.swap 0 1 q) = -realSign q := by
  fin_cases q <;> norm_num [Equiv.swap_apply_def,realSign]

theorem phase_row_variance (v : I → X → ℂ) (s : X) :
    (∑ ω : PhaseSpace I X, ‖phaseRow v ω s‖^2)/(Fintype.card (PhaseSpace I X):ℝ) =
      ∑ i, (∑ x, ‖v i x‖^2)/(Fintype.card X:ℝ) := by
  exact row_variance (fun i x q => phaseScalar q*v i x) phaseNeg
    (by intro i x q; dsimp; rw [phaseNeg_scalar,neg_mul])
    (fun i x => ‖v i x‖^2) (by intro i x q; simp [norm_mul,phaseScalar_norm]) s

theorem real_row_variance (v : I → X → ℝ) (s : X) :
    (∑ ω : RealPhaseSpace I X, ‖realPhaseRow v ω s‖^2)/(Fintype.card (RealPhaseSpace I X):ℝ) =
      ∑ i, (∑ x, ‖v i x‖^2)/(Fintype.card X:ℝ) := by
  exact row_variance (fun i x q => realSign q*v i x) (Equiv.swap 0 1)
    (by intro i x q; dsimp; rw [realSign_neg,neg_mul])
    (fun i x => ‖v i x‖^2) (by intro i x q; fin_cases q <;> simp [realSign]) s

#print axioms phase_row_variance
#print axioms real_row_variance
end
end RosWeighted
