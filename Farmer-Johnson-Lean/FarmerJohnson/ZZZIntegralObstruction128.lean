import FarmerJohnson.ZZIntegralGrowth128
import FarmerJohnson.Mollification
import FarmerJohnson.IntegralNetBlock

/-! The smooth bounded-Lipschitz extension lower bound needs only the unit-ball
flux/trace inequality for smooth Lipschitz fields, thanks to actual mollification. -/
open scoped BigOperators RealInnerProductSpace NNReal ContDiff
namespace FarmerJohnson.IntegralBlock
open GrothTrace
noncomputable section

def SmoothUnitBallFluxTracePrinciple (d : ℕ) : Prop :=
  ∀ (Φ : L2Vec d → L2Vec d), ContDiff ℝ ∞ Φ →
    (∃ L : NNReal, LipschitzWith L Φ) → ∀ a b : ℝ,
    (∀ x, ‖x‖ = 1 → a ≤ ⟪Φ x,x⟫) →
    (∀ x, ‖x‖ ≤ 1 → LinearMap.trace ℝ (L2Vec d) (fderiv ℝ Φ x).toLinearMap ≤ b) →
    (d:ℝ)*a ≤ b

variable {S : Type*} [Fintype S] {d : ℕ}

theorem graph_flux_trace_inequality128_smooth [DecidableEq S]
    (v : S → Fin d → ℝ) (δ : ℝ) (hδ : 0 < δ) (hd : 0 < d)
    (hv : ∀ i, euclideanSq (v i) ≤ 1)
    (hnet : ∀ x : L1Vec d, ‖oneToTwo d x‖ = 1 → ∃ s : S, ∑ k, |x k-v s k| ≤ δ)
    (F : (SignCube d → ℝ) → GraphTarget v δ) (L : NNReal)
    (hF : LipschitzWith L F)
    (hext : ∀ s, F (signEmbedding (v s)) = graphBlockMap v δ s)
    (hFlux : SmoothUnitBallFluxTracePrinciple d) (ε : ℝ) (hε : 0 < ε) :
    1-((L+1:ℝ)*δ+ε) ≤ 256*(L:ℝ)/(δ*Real.sqrt d) := by
  obtain ⟨H,hH,hHLip,herr⟩ := FarmerJohnson.Mollification.exists_smooth_approximation F L hF ε hε
  have hHdiff : Differentiable ℝ H := hH.differentiable (by norm_num)
  let Φ := euclideanCompose v δ H
  have hΦ : ContDiff ℝ ∞ Φ :=
    (graphQCLM v δ).contDiff.comp (hH.comp (signRCLM d).contDiff)
  have hΦLip : ∃ L : NNReal, LipschitzWith L Φ :=
    ⟨_, (graphQCLM v δ).lipschitz.comp (hHLip.comp (signRCLM d).lipschitz)⟩
  have hboundary : ∀ x : L2Vec d, ‖x‖ = 1 →
      1-((L+1:ℝ)*δ+ε) ≤ ⟪Φ x,x⟫ := by
    intro x hx
    let y := (oneToTwo d).symm x
    have hy : oneToTwo d y = x := (oneToTwo d).apply_symm_apply x
    obtain ⟨s,hs⟩ := hnet y (by rwa [hy])
    have h := graph_sphere_flux_lower v δ ε L F H hF hext herr y (by rwa [hy]) s hs
    rw [hy] at h
    exact h
  have htrace : ∀ x : L2Vec d, ‖x‖ ≤ 1 →
      LinearMap.trace ℝ (L2Vec d) (fderiv ℝ Φ x).toLinearMap ≤ 256*(L:ℝ)*Real.sqrt d/δ := by
    intro x _
    exact (le_abs_self _).trans
      (euclideanCompose_trace_bound128 v δ hδ H L hHLip x (hHdiff _) hd hv)
  have h := hFlux Φ hΦ hΦLip _ _ hboundary htrace
  have hdR : (0:ℝ) < d := by exact_mod_cast hd
  have hsq : (Real.sqrt (d:ℝ))^2 = d := Real.sq_sqrt hdR.le
  have hs : 0 < Real.sqrt (d:ℝ) := Real.sqrt_pos.2 hdR
  apply (le_div_iff₀ (mul_pos hδ hs)).mpr
  have hm := mul_le_mul_of_nonneg_right h hδ.le
  rw [div_mul_cancel₀ _ hδ.ne'] at hm
  have he : (1-((L+1:ℝ)*δ+ε))*(δ*Real.sqrt d)*Real.sqrt d =
      (d:ℝ)*(1-((L+1:ℝ)*δ+ε))*δ := by
    calc
      _ = (Real.sqrt (d:ℝ))^2*(1-((L+1:ℝ)*δ+ε))*δ := by ring
      _ = _ := by rw [hsq]
  rw [← he] at hm
  exact le_of_mul_le_mul_right hm hs

/-- The graph net block has extension constants growing as d^(1/4),
with completely explicit numerical constant 514. -/
theorem graph_net_extension_growth128_smooth (d : ℕ) (hd : 16 ≤ d)
    (s : Finset (L1Vec d))
    (hs : ∀ x ∈ s, ‖oneToTwo d x‖ = 1)
    (hcover : ∀ x : L1Vec d, ‖oneToTwo d x‖ = 1 → ∃ y ∈ s, dist x y < (Real.sqrt (Real.sqrt d))⁻¹)
    (F : (SignCube d → ℝ) → GraphTarget (fun x : s => fun k => x.val k) ((Real.sqrt (Real.sqrt d))⁻¹))
    (L : NNReal) (hF : LipschitzWith L F)
    (hext : ∀ x : s, F (signEmbedding (fun k => x.val k)) =
      graphBlockMap (fun x : s => fun k => x.val k) ((Real.sqrt (Real.sqrt d))⁻¹) x)
    (hFlux : SmoothUnitBallFluxTracePrinciple d) :
    Real.sqrt (Real.sqrt d)/514 ≤ (L:ℝ) := by
  classical
  let v : s → Fin d → ℝ := fun x k => x.val k
  let δ : ℝ := (Real.sqrt (Real.sqrt d))⁻¹
  have hd' : 0 < d := by omega
  have hdR : (0:ℝ) < d := by exact_mod_cast hd'
  have hδ : 0 < δ := inv_pos.mpr (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hdR))
  have hv : ∀ i : s, euclideanSq (v i) ≤ 1 := fun i =>
    euclideanSq_le_one_of_norm (oneToTwo d i.val) (hs i.val i.property)
  have hnet : ∀ x : L1Vec d, ‖oneToTwo d x‖=1 → ∃ y : s, ∑ k, |x k-v y k| ≤ δ := by
    intro x hx
    obtain ⟨y,hy,hxy⟩ := hcover x hx
    refine ⟨⟨y,hy⟩,?_⟩
    rw [PiLp.dist_eq_of_L1] at hxy
    exact hxy.le
  have H := extension_growth_from_divergence d hd 128 (L:ℝ) (by norm_num) (fun ε hε => by
    have h := graph_flux_trace_inequality128_smooth v δ hδ hd' hv hnet F L hF hext hFlux ε hε
    linarith [h])
  norm_num at H
  exact H


/-- Genuine graph block with uniformly bounded summing norm and
large extension constants, conditional only on the smooth flux principle. -/
theorem exists_growth_graph_net_block128_smooth (d : ℕ) (hd : 16 ≤ d)
    (hFlux : SmoothUnitBallFluxTracePrinciple d) :
    ∃ s : Finset (L1Vec d),
      (∀ x ∈ s, ‖oneToTwo d x‖ = 1) ∧
      (let v : s → Fin d → ℝ := fun x k => x.val k
       let δ : ℝ := (Real.sqrt (Real.sqrt d))⁻¹
       LipschitzWith 1 (graphBlockMap v δ) ∧
       Summing.piLExtended (graphBlockMap v δ) 1 ≤ ENNReal.ofReal 4 ∧
       ∀ (F : (SignCube d → ℝ) → GraphTarget v δ) (L : NNReal),
         LipschitzWith L F →
         (∀ x : s, F (signEmbedding (v x)) = graphBlockMap v δ x) →
         Real.sqrt (Real.sqrt d)/514 ≤ (L:ℝ)) := by
  classical
  have hdR : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  let δ : ℝ := (Real.sqrt (Real.sqrt d))⁻¹
  have hδ : 0 < δ := inv_pos.mpr (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hdR))
  obtain ⟨s,hs,_,hcover,hblock⟩ := exists_graph_net_block d δ hδ
  exact ⟨s,hs,hblock.1,hblock.2,fun F L hF hext =>
    graph_net_extension_growth128_smooth d hd s hs hcover F L hF hext hFlux⟩

end
end FarmerJohnson.IntegralBlock

#print axioms FarmerJohnson.IntegralBlock.graph_flux_trace_inequality128_smooth
#print axioms FarmerJohnson.IntegralBlock.graph_net_extension_growth128_smooth
#print axioms FarmerJohnson.IntegralBlock.exists_growth_graph_net_block128_smooth
