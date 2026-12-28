import FarmerJohnson.IntegralShellFlux
import FarmerJohnson.ZZZIntegralObstruction128

/-! The smooth flux premise is discharged by the explicit shell argument. -/
open scoped RealInnerProductSpace NNReal ContDiff BigOperators
namespace FarmerJohnson.IntegralBlock
open GrothTrace

theorem smoothUnitBallFluxTracePrinciple (d : ℕ) : SmoothUnitBallFluxTracePrinciple d := by
  intro Φ hΦ hLip a b hsphere htrace
  obtain ⟨L,hL⟩ := hLip
  exact smooth_unit_ball_flux_trace Φ (hΦ.of_le (by norm_num)) L hL a b hsphere htrace

/-- The graph obstruction with no remaining flux hypothesis. -/
theorem exists_growth_graph_net_block128 (d : ℕ) (hd : 16 ≤ d) :
    ∃ s : Finset (L1Vec d),
      (∀ x ∈ s, ‖oneToTwo d x‖ = 1) ∧
      (let v : s → Fin d → ℝ := fun x k => x.val k
       let δ : ℝ := (Real.sqrt (Real.sqrt d))⁻¹
       LipschitzWith 1 (graphBlockMap v δ) ∧
       Summing.piLExtended (graphBlockMap v δ) 1 ≤ ENNReal.ofReal 4 ∧
       ∀ (F : (SignCube d → ℝ) → GraphTarget v δ) (L : NNReal),
         LipschitzWith L F →
         (∀ x : s, F (signEmbedding (v x)) = graphBlockMap v δ x) →
         Real.sqrt (Real.sqrt d)/514 ≤ (L:ℝ)) :=
  exists_growth_graph_net_block128_smooth d hd (smoothUnitBallFluxTracePrinciple d)

end FarmerJohnson.IntegralBlock
#print axioms FarmerJohnson.IntegralBlock.smoothUnitBallFluxTracePrinciple
#print axioms FarmerJohnson.IntegralBlock.exists_growth_graph_net_block128
