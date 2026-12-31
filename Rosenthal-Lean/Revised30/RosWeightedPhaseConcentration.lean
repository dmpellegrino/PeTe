import RosWeightedRowConcentration
open Finset
namespace RosWeighted
noncomputable section
variable {I X : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X] [Nonempty X]

theorem phase_truncated_concentration (v : I → X → ℂ)
    (hV : ∑ i, (∑ x, ‖v i x‖^2)/(Fintype.card X:ℝ) ≤ 1)
    (p H r : ℝ) (hp : 1 ≤ p) (hH : 0 < H) (hr : 0 < r) (s : X) :
    RosUnion.mass (univ.filter fun ω : PhaseSpace I X =>
      r ≤ |rowAverage (truncatedNormPower p H) (phaseRow v ω) -
        (∑ z : PhaseSpace I X, truncatedNormPower p H (phaseRow v z s))/
          (Fintype.card (PhaseSpace I X):ℝ)|) ≤
      2*Real.exp (-(Fintype.card X:ℝ)*r^2/(32*(p*H^(p-1))^2)) := by
  classical
  have hM : (0:ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
  have hbudget : ∑ u : I × X, ‖v u.1 u.2‖^2 ≤ (Fintype.card X:ℝ) := by
    rw [Fintype.sum_prod_type]
    rw [← sum_div,div_le_iff₀ hM,one_mul] at hV
    exact hV
  exact row_concentration (fun i a q => phaseScalar q*v i a)
    (fun u => ‖v u.1 u.2‖) (fun _ => norm_nonneg _) (by
      intro i a q; simp [norm_mul,phaseScalar_norm]) hbudget
    (truncatedNormPower p H) (p*H^(p-1)) r (by positivity) hr
    (truncatedNormPower_lipschitz p H hp hH.le) s

theorem real_truncated_concentration (v : I → X → ℝ)
    (hV : ∑ i, (∑ x, ‖v i x‖^2)/(Fintype.card X:ℝ) ≤ 1)
    (p H r : ℝ) (hp : 1 ≤ p) (hH : 0 < H) (hr : 0 < r) (s : X) :
    RosUnion.mass (univ.filter fun ω : RealPhaseSpace I X =>
      r ≤ |rowAverage (truncatedNormPower p H) (realPhaseRow v ω) -
        (∑ z : RealPhaseSpace I X, truncatedNormPower p H (realPhaseRow v z s))/
          (Fintype.card (RealPhaseSpace I X):ℝ)|) ≤
      2*Real.exp (-(Fintype.card X:ℝ)*r^2/(32*(p*H^(p-1))^2)) := by
  classical
  have hM : (0:ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
  have hbudget : ∑ u : I × X, ‖v u.1 u.2‖^2 ≤ (Fintype.card X:ℝ) := by
    rw [Fintype.sum_prod_type]
    rw [← sum_div,div_le_iff₀ hM,one_mul] at hV
    exact hV
  exact row_concentration (fun i a q => realSign q*v i a)
    (fun u => ‖v u.1 u.2‖) (fun _ => norm_nonneg _) (by
      intro i a q; fin_cases q <;> simp [realSign]) hbudget
    (truncatedNormPower p H) (p*H^(p-1)) r (by positivity) hr
    (truncatedNormPower_lipschitz p H hp hH.le) s

#print axioms phase_truncated_concentration
#print axioms real_truncated_concentration
end
end RosWeighted
