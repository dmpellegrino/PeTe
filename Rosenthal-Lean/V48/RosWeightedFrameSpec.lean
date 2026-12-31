import RosWeightedHeadFrame
open Finset
namespace RosWeighted
noncomputable section
variable {K : Type} [RCLike K]
def EuclideanFrame (p : ℝ) (K : Type) [RCLike K] (A C : ℝ) : Prop :=
  ∀ k : ℕ, 0 < k → ∃ L : ℕ, (∃ e : ℕ, L=2^e) ∧
    (L:ℝ) ≤ A*(k:ℝ)^(p/2) ∧
    ∃ J : (Fin k → K) →ₗ[K] (Fin L → K),
      (∀ u, (∑ a, ‖J u a‖^(2:ℝ))/(L:ℝ) = ∑ i, ‖u i‖^2) ∧
      (∀ u, (∑ a, ‖J u a‖^p)/(L:ℝ) ≤ C*(∑ i, ‖u i‖^2)^(p/2))
theorem head_lists_from_frame (p : ℝ) (hp : 2 < p) (A C : ℝ) (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hframe : EuclideanFrame p K A C) {n : ℕ} (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i) (k : Fin (n+1)) :
    ∃ J₀ : ℕ, ∃ l₀ : Fin J₀ → ℕ, (∀ j, ∃ e : ℕ, l₀ j=2^e) ∧
      (∑ j, (l₀ j:ℝ)^(1/(p-1))) ≤ A^(1/(p-1))*(k.val:ℝ)^(p/2/(p-1)) ∧
      ∃ G₀ : (Fin n → K) →ₗ[K] ((j : Fin J₀) → Fin (l₀ j) → K),
        (∀ x, listMoment 2 (G₀ x) = ∑ i, if i.val < k.val then (w i*‖x i‖)^2 else 0) ∧
        ∀ x, listMoment p (G₀ x) ≤ C*(∑ i, (w i*‖x i‖)^2)^(p/2) := by
  by_cases hk : k.val = 0
  · refine ⟨0,fun j => Fin.elim0 j,by simp,?_,0,?_,?_⟩
    · simp [hk]
      positivity
    · intro x
      simp [listMoment,hk]
    · intro x
      simp [listMoment]
      positivity
  · obtain ⟨L,hL,hLcost,J,hJ2,hJp⟩ := hframe k.val (Nat.pos_of_ne_zero hk)
    refine ⟨1,fun _ => L,fun _ => hL,?_,headFrameMap w k J,headFrameMap_second w k hw J hJ2,?_⟩
    · rw [Fin.sum_univ_one]
      have hr : 0 ≤ 1/(p-1) := div_nonneg zero_le_one (by linarith)
      have h := Real.rpow_le_rpow (Nat.cast_nonneg L) hLcost hr
      rw [Real.mul_rpow hA (Real.rpow_nonneg (Nat.cast_nonneg _) _),← Real.rpow_mul (Nat.cast_nonneg _),
        show p/2*(1/(p-1))=p/2/(p-1) by ring] at h
      exact h
    · intro x
      rw [headFrameMap_moment]
      refine (hJp (weightedHead w k x)).trans ?_
      rw [weightedHead_second w k hw]
      apply mul_le_mul_of_nonneg_left _ hC
      apply Real.rpow_le_rpow (sum_nonneg fun _ _ => by split <;> positivity) _ (by linarith)
      apply sum_le_sum
      intro i hi
      split <;> first | exact le_rfl | positivity
#print axioms head_lists_from_frame
end
end RosWeighted
