import RosWeightedFrameOrthogonalize
open Finset
namespace RosWeighted
noncomputable section
variable {K : Type} [RCLike K]

/-- It is enough to construct embeddings with a uniform lower normalized Euclidean
norm and an upper p-moment bound, at the required dimension. -/
theorem frame_of_almost_isometry (p A C a : ℝ) (hp : 0 ≤ p) (hC : 0 ≤ C) (ha : 0 < a)
    (h : ∀ k : ℕ, 0 < k → ∃ L : ℕ, (∃ e : ℕ, L = 2^e) ∧
        (L:ℝ) ≤ A*(k:ℝ)^(p/2) ∧
        ∃ T : EuclideanSpace K (Fin k) →ₗ[K] EuclideanSpace K (Fin L),
          (∀ u, a*‖u‖ ≤ ‖T u‖/Real.sqrt L) ∧
          (∀ u, (∑ i, ‖T u i‖^p)/(L:ℝ) ≤ C*‖u‖^p)) :
    EuclideanFrame p K A (C/a^p) := by
  intro k hk
  obtain ⟨L,hL,hcost,T,hlo,hup⟩ := h k hk
  have hLpos : 0 < L := by obtain ⟨e,rfl⟩ := hL; positivity
  have hs : 0 < Real.sqrt (L:ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hLpos)
  have hinj : Function.Injective T := by
    intro x y hxy
    have hzero : T (x-y) = 0 := by rw [map_sub,hxy,sub_self]
    have hh := hlo (x-y)
    rw [hzero,norm_zero,zero_div] at hh
    have hxy' : ‖x-y‖ = 0 := le_antisymm (nonpos_of_mul_nonpos_right hh ha) (norm_nonneg _)
    exact sub_eq_zero.mp (norm_eq_zero.mp hxy')
  refine ⟨L,hL,hcost,frame_whiten p (C/a^p) hLpos T hinj ?_⟩
  intro v
  have hv : ‖v‖ ≤ (‖T v‖/Real.sqrt L)/a := (le_div_iff₀ ha).2 (by simpa [mul_comm] using hlo v)
  calc
    _ ≤ C*‖v‖^p := hup v
    _ ≤ C*((‖T v‖/Real.sqrt L)/a)^p :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hv hp) hC
    _ = _ := by rw [Real.div_rpow (div_nonneg (norm_nonneg _) hs.le) ha.le]; ring

#print axioms frame_of_almost_isometry
end
end RosWeighted
