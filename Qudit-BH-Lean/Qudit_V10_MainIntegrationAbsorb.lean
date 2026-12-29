/- Account for the factor d-j in the weighted selection theorem, using
   precisely the residual bound written in Section 3 of the manuscript. -/
import Qudit_V10_MainIntegrationSupremum
open scoped BigOperators
open Classical QuditExponentSelection QuditExponentDeduction QuditMatrixLeft
namespace QuditMainIntegration
noncomputable section
attribute [local instance 10000] decEqUniform

def RawResidualEstimate (K : ℕ) (D : ℝ) : Prop :=
  ∀ (n d : ℕ), 0 < d → d ≤ n →
    ∀ (X : LocalBasis K n), BasisValid X →
    ∀ (b : Supports (Fin n) d → (Fin d → Alphabet K) → ℂ) (j : Fin d),
      QuditWeights.W (fun R : Supports (Fin n) (d-j) => R.val)
        (residual (fun S => ‖matrixHS (groupPart X b S)‖) j) ≤
          D^d * ‖groupOperator X b‖ * (K:ℝ) ^ ((j.val:ℝ)/2)

/-- Pass from every admissible array of weights, the form delivered by
    block iteration, to exactly the supremum W of the manuscript. -/
theorem rawResidual_of_weights (K : ℕ) (D : ℝ)
    (h : ∀ (n d : ℕ), 0 < d → d ≤ n →
      ∀ (X : LocalBasis K n), BasisValid X →
      ∀ (b : Supports (Fin n) d → (Fin d → Alphabet K) → ℂ) (j : Fin d)
        (w : Supports (Fin n) (d-j) → ℝ),
        QuditWeights.Admissible (fun R : Supports (Fin n) (d-j) => R.val) w →
        (∑ R, w R * residual (fun S => ‖matrixHS (groupPart X b S)‖) j R) ≤
          D^d * ‖groupOperator X b‖ * (K:ℝ)^((j.val:ℝ)/2)) :
    RawResidualEstimate K D := by
  intro n d hd hn X hX b j
  unfold QuditWeights.W
  apply csSup_le
  · refine ⟨_, ⟨fun _ => 0, ?_, rfl⟩⟩
    constructor
    · intro i
      exact le_rfl
    · intro v
      simp [QuditWeights.load]
  · rintro z ⟨w,hw,rfl⟩
    simpa only [QuditWeights.objective,mul_comm] using h n d hd hn X hX b j w hw

theorem rawResidual_absorb (K : ℕ) (D : ℝ) (hD : 0 ≤ D) (h : RawResidualEstimate K D) :
    ResidualEstimate K (2*D) := by
  intro n d hd hn X hX b j
  have hbound : (d:ℝ) ≤ (2:ℝ)^d := by
    exact_mod_cast (d.lt_two_pow_self).le
  have hrem : ((d-j.val : ℕ):ℝ) ≤ (2:ℝ)^d :=
    (by exact_mod_cast Nat.sub_le d j.val : ((d-j.val:ℕ):ℝ) ≤ (d:ℝ)).trans hbound
  calc
    _ ≤ ((d-j.val : ℕ):ℝ) * (D^d * ‖groupOperator X b‖ * (K:ℝ)^((j.val:ℝ)/2)) :=
      mul_le_mul_of_nonneg_left (h n d hd hn X hX b j) (by positivity)
    _ ≤ (2:ℝ)^d * (D^d * ‖groupOperator X b‖ * (K:ℝ)^((j.val:ℝ)/2)) :=
      mul_le_mul_of_nonneg_right hrem (by positivity)
    _ = _ := by rw [mul_pow]; ring

/-- Uniform version of the requested upper exponent, explicitly conditional
    on proving the manuscript's weighted residual estimate with a single
    absolute constant. -/
theorem conjecture_upper_of_rawResidual (D : ℝ) (hD : 0 < D)
    (h : ∀ K : ℕ, 2 ≤ K → RawResidualEstimate K D) :
    ∃ C : ℝ, 0 < C ∧ ∀ K : ℕ, 2 ≤ K → beta K ≤ C * (K:ℝ)^(1/4:ℝ) := by
  refine ⟨2*D, by positivity, ?_⟩
  intro K hK
  exact beta_upper K hK (2*D) (by positivity)
    (rawResidual_absorb K D hD.le (h K hK))

end
end QuditMainIntegration
#print axioms QuditMainIntegration.rawResidual_of_weights
#print axioms QuditMainIntegration.rawResidual_absorb
#print axioms QuditMainIntegration.conjecture_upper_of_rawResidual
