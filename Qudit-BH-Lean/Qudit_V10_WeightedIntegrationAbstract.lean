/- Section 7 integration modulo the concrete embedding of the word C*-algebra.
   All conditions are precise interfaces, not additional axioms. -/
import Qudit_V10_WeightedIntegrationNorm
import Qudit_V10_WeightedIntegrationCompare
import Qudit_V10_Lemma52
open scoped BigOperators InnerProductSpace InnerProduct
namespace QuditWeightedIntegration
open Classical QuditBlockTrace QuditVacuum62 QuditWeightedFinal QuditWeightedConcrete
open QuditTraceBridge QuditLemma61 QuditExponentSelection QuditLemma52 QuditLemma51Stage2
noncomputable section
set_option maxHeartbeats 1500000
variable {ν : Type*} [Fintype ν] {m r : ℕ}
local notation "BW'" => BW ν m r
local notation "G" => Supports ν r
local notation "ℓ²(" I ")" => lp (fun _ : I => ℂ) 2
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

theorem signMax_bound (D : ν → A) (K : ℝ)
    (h : ∀ ε : ν → Bool, ‖signedSum D ε‖ ≤ K) : signMax D ≤ K := by
  unfold signMax
  apply Finset.max'_le
  intro y hy
  obtain ⟨e,_,rfl⟩ := Finset.mem_image.mp hy
  exact h e

/-- Optimizer-to-criterion chain under a tracial word-algebra realization. -/
theorem weighted_real_block_of_realization (blk : ν → Fin r) (f : BW' → ℝ) (hr : 0<r)
    (tr : RealTrace A) (ι : A →⋆ₐ[ℝ] Op ν m) (hι : Function.Injective ι)
    (hNorm : ∀ a, ‖a‖ = ‖ι a‖) (hTrace : ∀ a, tr.toLinearMap a = τ (ι a))
    (lift : (BW' → ℝ) → A) (hLift : ∀ g, ι (lift g) = F blk g)
    (θ : ν → A ≃⋆ₐ[ℝ] A) (htrθ : ∀ v a, tr.toLinearMap (θ v a) = tr.toLinearMap a)
    (hθ : ∀ v a, θ v (θ v a) = a)
    (hproj : ∀ v g, algProj (θ v) (lift g) = lift (coeffProj blk g v))
    {κ : Type*} [Fintype κ] [Nonempty κ]
    (X : Option (Fin m) → ℓ²(κ) →L[ℂ] ℓ²(κ)) (hX0 : X none = 1)
    (horth : ∀ i j, QuditLocalHS.normalizedTrace ((X i)† ∘L X j) = if i=j then 1 else 0)
    (hcard : Fintype.card (Option (Fin m)) = Fintype.card κ * Fintype.card κ)
    (hXsa : ∀ i, (X i)† = X i)
    (T : BW' → ℓ²(ν→κ) →L[ℂ] ℓ²(ν→κ))
    (hT : ∀ w, Valid blk w → ∀ x y,
      ⟪e x,T w (e y)⟫_ℂ = ∏ v, ⟪e (x v),X (siteLetterFin blk w v) (e (y v))⟫_ℂ) :
    QuditWeights.W (fun s : G => s.val) (groupNorm blk f) ≤
      (4 * L r * r * 2^r) * ‖∑ w, ((pad blk f w : ℝ) : ℂ) • T w‖ := by
  obtain ⟨lam,hl,hn,hW,hrec⟩ := normalized_exists blk f hr
  let g := normalize blk f lam
  let B : ν → A := fun i => lift (coeffProj blk g i)
  have hB (i : ν) : ι (B i) = P blk i g := by
    change ι (lift (coeffProj blk g i)) = P blk i g
    rw [hLift,F_coeffProj]
  have hsa (i : ν) : IsSelfAdjoint (B i) := by
    apply hι
    rw [map_star,hB,← F_coeffProj]
    exact F_selfadjoint _ _
  have htn (a : A) : ‖traceJ tr a‖ = ‖ι a (e vacuum)‖ := by
    have hs := traceJ_norm_sq tr a
    rw [hTrace,map_mul,map_star,τ_star_mul] at hs
    nlinarith [norm_nonneg (traceJ tr a),norm_nonneg (ι a (e vacuum))]
  have hfix (i : ν) : algProj (θ i) (B i) = B i := by
    change algProj (θ i) (lift (coeffProj blk g i)) = lift (coeffProj blk g i)
    rw [hproj]
    apply hι
    rw [hLift,hLift,F_coeffProj,F_coeffProj]
    unfold P
    congr 1
    funext w
    unfold masked
    rw [coeffProj_pad]
    unfold coeffProj masked
    by_cases h : support blk i w <;> simp [h]
  have hcrit (i : ν) : Real.sqrt (tr.toLinearMap ((B i)^4)) +
      Real.sqrt (∑ j, ‖traceJ tr (B i*B j-B j*B i)‖^2) ≤
      L r * ‖traceJ tr (B i)‖ := by
    have h4 : star (B i*B i)*(B i*B i) = (B i)^4 := by
      rw [star_mul,(hsa i).star_eq]
      noncomm_ring
    have hsq := traceJ_norm_sq tr (B i*B i)
    rw [h4,htn,map_mul,hB] at hsq
    rw [← hsq,Real.sqrt_sq_eq_abs,abs_of_nonneg (norm_nonneg _)]
    have hcomm (j : ν) : ‖traceJ tr (B i*B j-B j*B i)‖ =
        ‖QuditTraceBridge.commutator (P blk i g) (P blk j g) (e vacuum)‖ := by
      rw [htn,map_sub,map_mul,map_mul,hB,hB]
      rfl
    simp only [hcomm,htn,hB]
    exact actual_criterion blk g hn i
  have hh := lemma52_full tr (L r) (L_pos r) B hsa θ htrθ hθ hfix hcrit lam hl
  simp only [htn,hB] at hh
  change QuditWeights.W (fun s : G => s.val) (groupNorm blk f) =
      ∑ i, lam i * ‖P blk i g (e vacuum)‖^2 at hW
  rw [← hW] at hh
  obtain ⟨hc,hs⟩ := signed_projection_bound blk f X hX0 horth hcard hXsa T hT
  let D := weightedD θ lam B
  have hd (i : ν) : ι (D i) = P blk i f := by
    unfold D weightedD
    simp only [map_sum,map_smul,B,hproj,hLift,F_coeffProj]
    exact weighted_double_projection blk f lam hrec i
  have hsign : signMax D ≤ (r:ℝ) * ‖F blk f‖ := by
    apply signMax_bound
    intro ε
    rw [hNorm]
    unfold signedSum
    simp only [map_sum,map_smul,hd]
    exact hs ε
  have hnL := (L_pos r).le
  calc
    _ ≤ 4 * L r * signMax D := hh
    _ ≤ 4 * L r * ((r:ℝ) * ‖F blk f‖) := by
      gcongr <;> positivity
    _ ≤ 4 * L r * ((r:ℝ) * (2^r * ‖∑ w, ((pad blk f w : ℝ) : ℂ) • T w‖)) := by
      gcongr <;> positivity
    _ = _ := by ring

#print axioms weighted_real_block_of_realization
end
end QuditWeightedIntegration
