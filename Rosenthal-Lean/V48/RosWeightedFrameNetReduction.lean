import RosWeightedFrameNet
open Finset
namespace RosWeighted
noncomputable section

/-- A fixed Euclidean ball net of cardinality at most 33^k suffices for
checking almost-Euclidean embeddings; p-moments need not be estimated
pointwise on the whole sphere. -/
theorem frame_net_to_almost_isometry (p : ℝ) (hp : 2 < p) {k L : ℕ} (hL : 0 < L)
    (D : Finset (EuclideanSpace ℝ (Fin k))) 
    (hcover : ∀ x : EuclideanSpace ℝ (Fin k), ‖x‖ ≤ 1 → ∃ y ∈ D, ‖x-y‖ ≤ 1/16)
    (T : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] EuclideanSpace ℝ (Fin L))
    (B : ℝ) (hB : 0 ≤ B)
    (h2 : ∀ u ∈ D, (1/2)*‖u‖ ≤ ‖T u‖/Real.sqrt L ∧ ‖T u‖/Real.sqrt L ≤ 2)
    (hP : ∀ u ∈ D, ((∑ i, ‖T u i‖^p)/(L:ℝ))^(1/p) ≤ B) :
    (∀ u, (1/3)*‖u‖ ≤ ‖T u‖/Real.sqrt L) ∧
    (∀ u, (∑ i, ‖T u i‖^p)/(L:ℝ) ≤ (16*B/15)^p * ‖u‖^p) := by
  let I := EuclideanSpace ℝ (Fin k)
  let O := EuclideanSpace ℝ (Fin L)
  let T₂ : I →L[ℝ] O := (Real.sqrt L)⁻¹ • T.toContinuousLinearMap
  have hs : 0 < Real.sqrt (L:ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hL)
  have heq2 : ∀ u, ‖T₂ u‖ = ‖T u‖/Real.sqrt L := by
    intro u
    change ‖(Real.sqrt L)⁻¹ • T u‖ = _
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs.le), div_eq_inv_mul]
  have ht₂ := frame_net_two_sided D (1/16) (1/2) 2 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hcover T₂ (by intro y hy; rw [heq2]; exact h2 y hy)
  refine ⟨?_,?_⟩
  · intro u
    have ht := (ht₂ u).1
    rw [heq2] at ht
    norm_num at ht
    linarith [norm_nonneg u]
  · letI : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr (by linarith)⟩
    let P := PiLp (ENNReal.ofReal p) (fun _ : Fin L => ℝ)
    let e : O ≃ₗ[ℝ] P := (WithLp.linearEquiv 2 ℝ (Fin L → ℝ)).trans
      (WithLp.linearEquiv (ENNReal.ofReal p) ℝ (Fin L → ℝ)).symm
    let Tₚ : I →L[ℝ] P := ((L:ℝ)^(1/p))⁻¹ • (e.toLinearMap.comp T).toContinuousLinearMap
    have hpc : 0 < p := by linarith
    have heqP : ∀ u, ‖Tₚ u‖ = ((∑ i, ‖T u i‖^p)/(L:ℝ))^(1/p) := by
      intro u
      change ‖((L:ℝ)^(1/p))⁻¹ • e (T u)‖ = _
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg _) _)),
        PiLp.norm_eq_sum (by rw [ENNReal.toReal_ofReal hpc.le]; exact hpc),
        ENNReal.toReal_ofReal hpc.le, Real.div_rpow (sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _) (Nat.cast_nonneg _)]
      simp only [div_eq_inv_mul]
      rfl
    have hOp := frame_net_opNorm D (1/16) B (by norm_num) (by norm_num) hB hcover Tₚ
      (by intro u hu; rw [heqP]; exact hP u hu)
    intro u
    have hU := (Tₚ.le_opNorm u).trans (mul_le_mul_of_nonneg_right hOp (norm_nonneg u))
    rw [heqP] at hU
    have hp' := Real.rpow_le_rpow (Real.rpow_nonneg (div_nonneg (sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _) (Nat.cast_nonneg _)) _) hU hpc.le
    rw [← Real.rpow_mul (div_nonneg (sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _) (Nat.cast_nonneg _)),
      one_div_mul_cancel hpc.ne', Real.rpow_one,
      Real.mul_rpow (div_nonneg hB (by norm_num)) (norm_nonneg _)] at hp'
    convert hp' using 2 <;> try ring

#print axioms frame_net_to_almost_isometry
end
end RosWeighted
