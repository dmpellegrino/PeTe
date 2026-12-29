/- Complex splitting for site-dependent Hermitian bases. -/
import Qudit_V10_WeightedIntegrationComplexParts
import Qudit_V10_WeightedIntegrationSiteBridge
open scoped BigOperators InnerProductSpace InnerProduct
namespace QuditWeightedIntegration
open Classical QuditBlockTrace QuditVacuum62 QuditWeightedConcrete
open QuditLemma61 QuditExponentSelection
noncomputable section
variable {ν : Type*} [Fintype ν] {m r : ℕ}
local notation "ℓ²(" I ")" => lp (fun _ : I => ℂ) 2
local notation "Site" => ν → Option (Fin m)
local notation "W" => BW ν m r
local notation "G" => Supports ν r
set_option maxHeartbeats 300000

theorem physical_tensor_selfAdjoint_site {κ : Type*} [Fintype κ]
    (X : ν → Option (Fin m) → ℓ²(κ) →L[ℂ] ℓ²(κ)) (hXsa : ∀ v i, (X v i)† = X v i)
    (s : Site) (T : ℓ²(ν→κ) →L[ℂ] ℓ²(ν→κ))
    (hT : ∀ x y, ⟪e x,T (e y)⟫_ℂ = ∏ v, ⟪e (x v),X v (s v) (e (y v))⟫_ℂ) :
    star T = T := by
  apply clm_ext_e
  intro y
  ext x
  rw [← inner_e,← inner_e]
  change ⟪e x,(T†) (e y)⟫_ℂ = _
  rw [ContinuousLinearMap.adjoint_inner_right,← inner_conj_symm,hT,hT,map_prod]
  apply Finset.prod_congr rfl
  intro v _
  rw [inner_conj_symm,← ContinuousLinearMap.adjoint_inner_right,hXsa]

theorem site_weighted_of_padded {κ : Type*} [Fintype κ]
    (blk : ν → Fin r) (a : Site → ℂ) (ha : ∀ s, ¬ Transversal blk s → a s = 0)
    (T : Site → ℓ²(ν→κ) →L[ℂ] ℓ²(ν→κ)) (C : ℝ)
    (h : ∀ f : W → ℂ, QuditWeights.W (fun s : G => s.val) (groupNormComplex blk f) ≤
      C * ‖∑ w, pad blk f w • T (siteLetterFin blk w)‖) :
    QuditWeights.W (fun s : G => s.val) (siteGroupNorm a) ≤ C * ‖∑ s, a s • T s‖ := by
  have h' := h (fun w => a (siteLetterFin blk w))
  rw [show groupNormComplex blk (fun w => a (siteLetterFin blk w)) = siteGroupNorm a
    from funext (groupNorm_reindex blk a ha),operator_reindex blk a ha T] at h'
  exact h'

theorem admissible_site_objective_le_W (a : Site → ℂ) (hr : 0<r)
    (b : G → ℝ) (hb : QuditWeights.Admissible (fun s : G => s.val) b) :
    QuditWeights.objective (siteGroupNorm a) b ≤ QuditWeights.W (fun s : G => s.val) (siteGroupNorm a) := by
  let S := fun s : G => s.val
  let c : G → ℝ := siteGroupNorm a
  have hc : ∀ s, 0 ≤ c s := fun _ => Real.sqrt_nonneg _
  obtain ⟨lam,hl⟩ := QuditWeights.exists_minimizer S c hc
    (fun s => Finset.card_pos.mp (by rw [s.property]; exact hr))
  rw [QuditWeights.W_eq_multiplier S c lam hc hl]
  exact (QuditWeights.optimum S c lam hc hl).1 b hb

#print axioms physical_tensor_selfAdjoint_site
#print axioms site_weighted_of_padded
#print axioms admissible_site_objective_le_W
end
end QuditWeightedIntegration
