import RosWeightedEndpointTheoremB
open scoped ENNReal
namespace RosWeighted
noncomputable section
variable (p : ℝ≥0∞) [Fact (1≤p)]
variable (K : Type) [RCLike K] [InnerProductSpace ℝ K]

def endpointUniversal : Prop :=
  ∀ d : ℝ, 0≤d →
    ((∀ (n : ℕ) (w : Fin n→ℝ), (∀ i, 0≤w i) → (∀ i, w i≤1) →
      ∃ N : ℕ, Fits p (K:=K) w d N) ↔ (2:ℝ)^(1/p.toReal)≤d)

def endpointNear : Prop :=
    ∃ C : ℝ, 0<C ∧ ∃ t₀ : ℕ, 2≤t₀ ∧ ∀ t≥t₀,
      t≤endpointN p.toReal t ∧
      (∀ i, 0≤endpointW p.toReal t i) ∧ (∀ i, endpointW p.toReal t i≤1) ∧
      Fits p (K:=K) (endpointW p.toReal t) 2 (endpointMinDim p K (endpointW p.toReal t) 2) ∧
      ∀ η : ℝ, 0≤η → η≤1 →
        Fits p (K:=K) (endpointW p.toReal t) ((2+η)^(1/p.toReal))
          (endpointMinDim p K (endpointW p.toReal t) ((2+η)^(1/p.toReal))) ∧
        (endpointMinDim p K (endpointW p.toReal t) 2:ℝ) ≤
          C*(η+(endpointN p.toReal t:ℝ)^(-(p.toReal-2)/(p.toReal+6)))*
            (endpointMinDim p K (endpointW p.toReal t) ((2+η)^(1/p.toReal)):ℝ)

/-- The complete V48 Theorem B over the real field.  The second statement
uses multiplication by the strictly positive denominator. -/
theorem RosenthalV48_theoremB_real (hp : 2<p.toReal) :
    endpointUniversal p ℝ ∧ endpointNear p ℝ := by
  constructor
  · intro d hd
    exact critical_threshold_real p hp d hd
  · exact endpoint_theoremB p ℝ hp (endpoint_tail_upper_real p hp)
      (fun n w hw hw1 => RosenthalV48_critical_upper_real p hp w hw hw1)

/-- The complete V48 Theorem B over the complex field. -/
theorem RosenthalV48_theoremB_complex (hp : 2<p.toReal) :
    endpointUniversal p ℂ ∧ endpointNear p ℂ := by
  constructor
  · intro d hd
    exact critical_threshold_complex p hp d hd
  · exact endpoint_theoremB p ℂ hp (endpoint_tail_upper_complex p hp)
      (fun n w hw hw1 => RosenthalV48_critical_upper_complex p hp w hw hw1)

#print axioms RosenthalV48_theoremB_real
#print axioms RosenthalV48_theoremB_complex
end
end RosWeighted
