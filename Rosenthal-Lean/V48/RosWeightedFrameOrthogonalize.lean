import RosWeightedFrameSpec
import Mathlib.Analysis.InnerProductSpace.PiL2
open Finset
namespace RosWeighted
noncomputable section
variable {K : Type} [RCLike K]

theorem euclidean_norm_sq {k : ℕ} (x : EuclideanSpace K (Fin k)) :
    ‖x‖^2 = ∑ i, ‖x i‖^2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)]

/-- Replace an injective finite-dimensional Euclidean embedding by an isometric
embedding with exactly the same range. No matrix inverse or spectral estimate is needed. -/
theorem frame_range_isometry {k L : ℕ} (T : EuclideanSpace K (Fin k) →ₗ[K] EuclideanSpace K (Fin L))
    (hT : Function.Injective T) :
    ∃ J : EuclideanSpace K (Fin k) →ₗ[K] EuclideanSpace K (Fin L),
      (∀ u, ‖J u‖ = ‖u‖) ∧ (∀ u, ∃ v, T v = J u) := by
  let R := LinearMap.range T
  have hR : Module.finrank K R = k := by
    rw [← (LinearEquiv.ofInjective T hT).finrank_eq, finrank_euclideanSpace_fin]
  let b := (stdOrthonormalBasis K R).reindex (finCongr hR)
  let J := R.subtype.comp b.repr.symm.toLinearEquiv.toLinearMap
  refine ⟨J,?_,?_⟩
  · intro u
    exact b.repr.symm.norm_map u
  · intro u
    exact LinearMap.mem_range.mp (b.repr.symm u).property

/-- Whitening a frame preserves every moment bound expressed in terms of the
output Euclidean norm, and makes the normalized second moment exact. -/
theorem frame_whiten {k L : ℕ} (p C : ℝ) (hL : 0 < L)
    (T : EuclideanSpace K (Fin k) →ₗ[K] EuclideanSpace K (Fin L))
    (hT : Function.Injective T)
    (hTp : ∀ v, (∑ a, ‖T v a‖^p)/(L:ℝ) ≤ C*(‖T v‖/Real.sqrt L)^p) :
    ∃ J : (Fin k → K) →ₗ[K] (Fin L → K),
      (∀ u, (∑ a, ‖J u a‖^(2:ℝ))/(L:ℝ) = ∑ i, ‖u i‖^2) ∧
      (∀ u, (∑ a, ‖J u a‖^p)/(L:ℝ) ≤ C*(∑ i, ‖u i‖^2)^(p/2)) := by
  obtain ⟨Q,hQ,hQR⟩ := frame_range_isometry T hT
  let e₁ := WithLp.linearEquiv 2 K (Fin k → K)
  let e₂ := WithLp.linearEquiv 2 K (Fin L → K)
  let J := (RCLike.ofReal (Real.sqrt L) : K) • (e₂.toLinearMap.comp (Q.comp e₁.symm.toLinearMap))
  have hs : 0 < Real.sqrt (L:ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hL)
  have hJ : ∀ u a, ‖J u a‖ = Real.sqrt L * ‖Q (e₁.symm u) a‖ := by
    intro u a
    change ‖(RCLike.ofReal (Real.sqrt L) : K) * Q (e₁.symm u) a‖ = _
    rw [norm_mul, RCLike.norm_ofReal, abs_of_pos hs]
  refine ⟨J,?_,?_⟩
  · intro u
    simp_rw [hJ, show (2:ℝ) = (2:ℕ) by norm_num, Real.rpow_natCast, mul_pow,
      ← mul_sum, Real.sq_sqrt (Nat.cast_nonneg L)]
    rw [← euclidean_norm_sq (Q (e₁.symm u)), hQ]
    rw [mul_comm, mul_div_cancel_right₀ _ (by positivity)]
    rw [euclidean_norm_sq]
    rfl
  · intro u
    obtain ⟨v,hv⟩ := hQR (e₁.symm u)
    have hpv := hTp v
    rw [hv] at hpv
    simp_rw [hJ, Real.mul_rpow hs.le (norm_nonneg _), ← mul_sum]
    rw [mul_div_assoc]
    calc
      _ ≤ (Real.sqrt ↑L)^p * (C * (‖Q (e₁.symm u)‖/Real.sqrt ↑L)^p) :=
        mul_le_mul_of_nonneg_left hpv (Real.rpow_nonneg hs.le _)
      _ = C * ‖e₁.symm u‖^p := by
        rw [hQ, ← mul_assoc, mul_comm ((Real.sqrt ↑L)^p) C, mul_assoc,
          ← Real.mul_rpow hs.le (div_nonneg (norm_nonneg _) hs.le),
          mul_div_cancel₀ _ hs.ne']
      _ = _ := by
        have hu : (∑ i, ‖u i‖^2) = ‖e₁.symm u‖^2 := (euclidean_norm_sq (e₁.symm u)).symm
        rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
        congr 2
        norm_num
        ring
#print axioms frame_range_isometry
#print axioms frame_whiten
end
end RosWeighted
