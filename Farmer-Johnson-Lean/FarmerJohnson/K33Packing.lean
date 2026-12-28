import Mathlib.Analysis.Convex.Uniform
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! A uniformly convex normed space has a quantitative three-point
packing gap: three pairwise 2-separated points cannot lie in a ball
whose radius is sufficiently close to one. The gap may be chosen below
any prescribed positive number. -/

namespace FarmerJohnson.K33Packing

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Near-diametral vectors in a ball of radius 1+ε must have small sum,
using the unit-ball uniform convexity modulus at separation 1/2. -/
theorem near_antipodal_of_modulus
    (δ ε : ℝ) (hδ : 0 < δ) (hε : 0 < ε) (hεD : ε ≤ δ/4)
    (hUC : ∀ x y : V, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → (1/2:ℝ) ≤ ‖x-y‖ → ‖x+y‖ ≤ 2-δ)
    (u v : V) (hu : ‖u‖ ≤ 1+ε) (hv : ‖v‖ ≤ 1+ε)
    (hsep : 2 ≤ ‖u-v‖) : ‖u+v‖ < (1+ε)/2 := by
  let R : ℝ := 1+ε
  have hR : 0 < R := by dsimp [R]; linarith
  have hRinv : 0 ≤ R⁻¹ := inv_nonneg.mpr hR.le
  have hx : ‖R⁻¹ • u‖ ≤ 1 := by
    rw [norm_smul_of_nonneg hRinv, ← div_eq_inv_mul]
    exact (div_le_iff₀ hR).mpr (by simpa [R] using hu)
  have hy : ‖R⁻¹ • (-v)‖ ≤ 1 := by
    rw [norm_smul_of_nonneg hRinv, norm_neg, ← div_eq_inv_mul]
    exact (div_le_iff₀ hR).mpr (by simpa [R] using hv)
  by_contra! hsum
  have hsep' : (1/2:ℝ) ≤ ‖R⁻¹ • u - R⁻¹ • (-v)‖ := by
    rw [← smul_sub, sub_neg_eq_add, norm_smul_of_nonneg hRinv, ← div_eq_inv_mul]
    apply (le_div_iff₀ hR).mpr
    dsimp [R]
    linarith
  have hbound := hUC (R⁻¹ • u) (R⁻¹ • (-v)) hx hy hsep'
  rw [← smul_add, ← sub_eq_add_neg, norm_smul_of_nonneg hRinv, ← div_eq_inv_mul] at hbound
  have hnorm := (div_le_iff₀ hR).mp hbound
  dsimp [R] at hnorm
  nlinarith [mul_nonneg hδ.le hε.le]

/-- The three-point packing lemma with explicit input modulus. -/
theorem no_three_of_modulus
    (δ ε : ℝ) (hδ : 0 < δ) (hε : 0 < ε) (hε1 : ε < 1) (hεD : ε ≤ δ/4)
    (hUC : ∀ x y : V, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → (1/2:ℝ) ≤ ‖x-y‖ → ‖x+y‖ ≤ 2-δ)
    (x y z : V) (hx : ‖x‖ ≤ 1+ε) (hy : ‖y‖ ≤ 1+ε) (hz : ‖z‖ ≤ 1+ε)
    (hxy : 2 ≤ ‖x-y‖) (hxz : 2 ≤ ‖x-z‖) (hyz : 2 ≤ ‖y-z‖) : False := by
  have hxy' := near_antipodal_of_modulus δ ε hδ hε hεD hUC x y hx hy hxy
  have hxz' := near_antipodal_of_modulus δ ε hδ hε hεD hUC x z hx hz hxz
  have htriangle : ‖y-z‖ ≤ ‖x+y‖ + ‖x+z‖ := by
    rw [show y-z = (x+y)-(x+z) by abel]
    exact norm_sub_le _ _
  linarith

/-- Arbitrarily small forbidden radius increment, with a real Mathlib
UniformConvexSpace assumption and arbitrary ball center. -/
theorem exists_packing_gap_lt [UniformConvexSpace V] (η : ℝ) (hη : 0 < η) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ ε < η ∧
      ∀ c x y z : V,
        ‖x-c‖ ≤ 1+ε → ‖y-c‖ ≤ 1+ε → ‖z-c‖ ≤ 1+ε →
        2 ≤ ‖x-y‖ → 2 ≤ ‖x-z‖ → 2 ≤ ‖y-z‖ → False := by
  obtain ⟨δ, hδ, hUC⟩ := exists_forall_closed_ball_dist_add_le_two_sub V
    (show (0:ℝ) < 1/2 by norm_num)
  let ε := min (η/2) (min (1/2) (δ/4))
  have hε : 0 < ε := by
    dsimp [ε]
    exact lt_min (by positivity) (lt_min (by norm_num) (by positivity))
  have hεη : ε ≤ η/2 := min_le_left _ _
  have hε1 : ε ≤ 1/2 := (min_le_right _ _).trans (min_le_left _ _)
  have hεD : ε ≤ δ/4 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨ε, hε, by linarith, by linarith, ?_⟩
  intro c x y z hx hy hz hxy hxz hyz
  apply no_three_of_modulus δ ε hδ hε (by linarith) hεD
    (fun u v hu hv huv => hUC hu hv huv) (x-c) (y-c) (z-c) hx hy hz
  · rwa [show x-c-(y-c)=x-y by abel]
  · rwa [show x-c-(z-c)=x-z by abel]
  · rwa [show y-c-(z-c)=y-z by abel]

/-- Closed-ball metric version, as used in the packing argument. -/
theorem exists_closedBall_packing_gap_lt [UniformConvexSpace V] (η : ℝ) (hη : 0 < η) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ ε < η ∧
      ∀ c x y z : V,
        x ∈ Metric.closedBall c (1+ε) → y ∈ Metric.closedBall c (1+ε) →
        z ∈ Metric.closedBall c (1+ε) →
        2 ≤ dist x y → 2 ≤ dist x z → 2 ≤ dist y z → False := by
  obtain ⟨ε, hε, hε1, hεη, h⟩ := exists_packing_gap_lt (V := V) η hη
  refine ⟨ε, hε, hε1, hεη, ?_⟩
  intro c x y z hx hy hz hxy hxz hyz
  exact h c x y z
    (by simpa [Metric.mem_closedBall, dist_eq_norm] using hx)
    (by simpa [Metric.mem_closedBall, dist_eq_norm] using hy)
    (by simpa [Metric.mem_closedBall, dist_eq_norm] using hz)
    (by simpa [dist_eq_norm] using hxy)
    (by simpa [dist_eq_norm] using hxz)
    (by simpa [dist_eq_norm] using hyz)

/-- The manuscript's packing statement, with ε in (0,1). -/
theorem exists_closedBall_packing_gap [UniformConvexSpace V] :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧
      ∀ c x y z : V,
        x ∈ Metric.closedBall c (1+ε) → y ∈ Metric.closedBall c (1+ε) →
        z ∈ Metric.closedBall c (1+ε) →
        2 ≤ dist x y → 2 ≤ dist x z → 2 ≤ dist y z → False := by
  obtain ⟨ε, hε, hε1, _, h⟩ := exists_closedBall_packing_gap_lt (V := V) 1 (by norm_num)
  exact ⟨ε, hε, hε1, h⟩

end FarmerJohnson.K33Packing

#print axioms FarmerJohnson.K33Packing.near_antipodal_of_modulus
#print axioms FarmerJohnson.K33Packing.no_three_of_modulus
#print axioms FarmerJohnson.K33Packing.exists_packing_gap_lt
#print axioms FarmerJohnson.K33Packing.exists_closedBall_packing_gap_lt
#print axioms FarmerJohnson.K33Packing.exists_closedBall_packing_gap
