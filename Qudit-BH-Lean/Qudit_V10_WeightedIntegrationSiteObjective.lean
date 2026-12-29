/- The direct admissible-weight form, with a dimension-free exponential
   constant, of the concrete single-block theorem. -/
import Qudit_V10_WeightedIntegration
open scoped BigOperators InnerProductSpace InnerProduct
namespace QuditWeightedIntegration
open Classical QuditExponentSelection QuditWeightedFinal QuditLemma61
noncomputable section
variable {ν : Type*} [Fintype ν] {m r : ℕ}
local notation "G" => Supports ν r
local notation "Site" => ν → Option (Fin m)
local notation "ℓ²(" I ")" => lp (fun _ : I => ℂ) 2
set_option maxHeartbeats 400000

theorem weighted_site_objective (blk : ν → Fin r) (a : Site → ℂ) (hr : 0<r)
    (ha : ∀ s, ¬ Transversal blk s → a s = 0)
    {κ : Type*} [Fintype κ] [Nonempty κ]
    (X : ν → Option (Fin m) → ℓ²(κ) →L[ℂ] ℓ²(κ)) (hX0 : ∀ v, X v none = 1)
    (horth : ∀ v i j, QuditLocalHS.normalizedTrace ((X v i)† ∘L X v j) = if i=j then 1 else 0)
    (hcard : Fintype.card (Option (Fin m)) = Fintype.card κ * Fintype.card κ)
    (hXsa : ∀ v i, (X v i)† = X v i)
    (T : Site → ℓ²(ν→κ) →L[ℂ] ℓ²(ν→κ))
    (hT : ∀ s x y, ⟪e x,T s (e y)⟫_ℂ = ∏ v, ⟪e (x v),X v (s v) (e (y v))⟫_ℂ)
    (b : G → ℝ) (hb : QuditWeights.Admissible (fun s : G => s.val) b) :
    (∑ S : G, b S * siteGroupNorm a S) ≤ (384:ℝ)^r * ‖∑ s, a s • T s‖ := by
  have h1 := admissible_site_objective_le_W a hr b hb
  have h2 := weighted_site_block blk a hr ha X hX0
    (fun v i j => by by_cases h : i=j <;> simpa [h] using horth v i j) hcard hXsa T hT
  have h3 := exponential_constant r (Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt hr)) 1 (by norm_num)
  simp only [one_pow,mul_one] at h3
  have he : (∑ S : G, b S * siteGroupNorm a S) = QuditWeights.objective (siteGroupNorm a) b := by
    unfold QuditWeights.objective
    simp_rw [mul_comm]
  rw [he]
  exact (h1.trans h2).trans (mul_le_mul_of_nonneg_right h3 (norm_nonneg _))

#print axioms weighted_site_objective
end
end QuditWeightedIntegration
