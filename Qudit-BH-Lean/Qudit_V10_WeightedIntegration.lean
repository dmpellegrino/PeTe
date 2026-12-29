/- Section 7: concrete weighted bound on transversal support expansions,
   including complex coefficients and site-dependent Hermitian bases. -/
import Qudit_V10_WordCStarConcrete
import Qudit_V10_WordCStarTraceInclusion
import Qudit_V10_WeightedIntegrationSiteAbstract
import Qudit_V10_WeightedIntegrationSiteParts
open scoped BigOperators InnerProductSpace InnerProduct
namespace QuditWeightedIntegration
open Classical QuditBlockTrace QuditVacuum62 QuditWeightedFinal QuditWeightedConcrete
open QuditLemma61 QuditExponentSelection QuditWordCStar
noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 100000
variable {ν : Type*} [Fintype ν] {m r : ℕ}
local notation "BW'" => BW ν m r
local notation "G" => Supports ν r
local notation "Site" => ν → Option (Fin m)
local notation "A'" => algebra ν (Fin m)
local notation "ℓ²(" I ")" => lp (fun _ : I => ℂ) 2

theorem weighted_real_block_site (blk : ν → Fin r) (f : BW' → ℝ) (hr : 0<r)
    {κ : Type*} [Fintype κ] [Nonempty κ]
    (X : ν → Option (Fin m) → ℓ²(κ) →L[ℂ] ℓ²(κ)) (hX0 : ∀ v, X v none = 1)
    (horth : ∀ v i j, QuditLocalHS.normalizedTrace ((X v i)† ∘L X v j) = if i=j then 1 else 0)
    (hcard : Fintype.card (Option (Fin m)) = Fintype.card κ * Fintype.card κ)
    (hXsa : ∀ v i, (X v i)† = X v i)
    (T : BW' → ℓ²(ν→κ) →L[ℂ] ℓ²(ν→κ))
    (hT : ∀ w, Valid blk w → ∀ x y,
      ⟪e x,T w (e y)⟫_ℂ = ∏ v, ⟪e (x v),X v (siteLetterFin blk w v) (e (y v))⟫_ℂ) :
    QuditWeights.W (fun s : G => s.val) (groupNorm blk f) ≤
      (4 * L r * r * 2^r) * ‖∑ w, ((pad blk f w : ℝ) : ℂ) • T w‖ := by
  apply weighted_real_block_site_of_realization (A:=A') blk f hr
    (trace (ν:=ν) (A:=Fin m)) (wordInclusion (ν:=ν) (m:=m))
    (wordInclusion_injective (ν:=ν) (m:=m))
    (wordInclusion_norm (ν:=ν) (m:=m)) (trace_eq_τ (ν:=ν) (m:=m))
    (liftF blk) (wordInclusion_liftF blk)
    (fun v => theta (A:=Fin m) {v}) (fun v a => theta_trace {v} a)
    (fun v a => theta_invol (A:=Fin m) {v} a) (fun v g => liftF_proj blk g v)
    X hX0 (fun v i j => by by_cases h : i=j <;> simpa [h] using horth v i j)
    hcard hXsa T hT

theorem weighted_complex_block_site (blk : ν → Fin r) (f : BW' → ℂ) (hr : 0<r)
    {κ : Type*} [Fintype κ] [Nonempty κ]
    (X : ν → Option (Fin m) → ℓ²(κ) →L[ℂ] ℓ²(κ)) (hX0 : ∀ v, X v none = 1)
    (horth : ∀ v i j, QuditLocalHS.normalizedTrace ((X v i)† ∘L X v j) = if i=j then 1 else 0)
    (hcard : Fintype.card (Option (Fin m)) = Fintype.card κ * Fintype.card κ)
    (hXsa : ∀ v i, (X v i)† = X v i)
    (T : BW' → ℓ²(ν→κ) →L[ℂ] ℓ²(ν→κ))
    (hT : ∀ w, Valid blk w → ∀ x y,
      ⟪e x,T w (e y)⟫_ℂ = ∏ v, ⟪e (x v),X v (siteLetterFin blk w v) (e (y v))⟫_ℂ) :
    QuditWeights.W (fun s : G => s.val) (groupNormComplex blk f) ≤
      (2*(4 * L r * r * 2^r)) * ‖∑ w, pad blk f w • T w‖ := by
  have hnonneg : 0 ≤ 4 * L r * (r:ℝ) * 2^r := by
    have h := (L_pos r).le
    positivity
  apply complex_block_of_real blk f hr _ hnonneg T
    (fun w hw => physical_tensor_selfAdjoint_site X hXsa (siteLetterFin blk w) (T w) (hT w hw))
  intro g
  apply weighted_real_block_site blk g hr X hX0
    (fun v i j => by by_cases h : i=j <;> simpa [h] using horth v i j)
    hcard hXsa T hT

/-- Weighted bound for the usual site-letter expansion, provided the
    support of every nonzero coefficient meets each block exactly once. -/
theorem weighted_site_block (blk : ν → Fin r) (a : Site → ℂ) (hr : 0<r)
    (ha : ∀ s, ¬ Transversal blk s → a s = 0)
    {κ : Type*} [Fintype κ] [Nonempty κ]
    (X : ν → Option (Fin m) → ℓ²(κ) →L[ℂ] ℓ²(κ)) (hX0 : ∀ v, X v none = 1)
    (horth : ∀ v i j, QuditLocalHS.normalizedTrace ((X v i)† ∘L X v j) = if i=j then 1 else 0)
    (hcard : Fintype.card (Option (Fin m)) = Fintype.card κ * Fintype.card κ)
    (hXsa : ∀ v i, (X v i)† = X v i)
    (T : Site → ℓ²(ν→κ) →L[ℂ] ℓ²(ν→κ))
    (hT : ∀ s x y, ⟪e x,T s (e y)⟫_ℂ = ∏ v, ⟪e (x v),X v (s v) (e (y v))⟫_ℂ) :
    QuditWeights.W (fun s : G => s.val) (siteGroupNorm a) ≤
      (2*(4 * L r * r * 2^r)) * ‖∑ s, a s • T s‖ := by
  apply site_weighted_of_padded blk a ha T _
  intro f
  apply weighted_complex_block_site blk f hr X hX0
    (fun v i j => by by_cases h : i=j <;> simpa [h] using horth v i j)
    hcard hXsa (fun w => T (siteLetterFin blk w))
  intro w _ x y
  exact hT _ x y

#print axioms weighted_real_block_site
#print axioms weighted_complex_block_site
#print axioms weighted_site_block
end
end QuditWeightedIntegration
