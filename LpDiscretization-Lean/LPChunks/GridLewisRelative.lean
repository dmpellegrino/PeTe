import LPChunks.PairedGridParam

open scoped BigOperators RealInnerProductSpace
namespace PTPairedGrid
open Finset PTHeight
universe u
set_option maxHeartbeats 1000000

/-- Extend the boundary estimate to all tests in Lewis coordinates. -/
theorem grid_relative_all {M d : ℕ} (x : Fin M → EuclideanSpace ℝ (Fin d))
    (w : Fin M → ℝ) (p W e : ℝ) (hp : 0 < p) (hW : 0 < W)
    (hball : ∀ y : EuclideanSpace ℝ (Fin d), (∑ i, |⟪x i,y⟫|^p) ≤ W → ‖y‖ ≤ 1)
    (hd : ∀ y : EuclideanSpace ℝ (Fin d), ‖y‖ ≤ 1 → (∑ i, |⟪x i,y⟫|^p) ≤ W →
      |∑ i, (w i-1)*|⟪x i,y⟫|^p|/W ≤ e) :
    ∀ y : EuclideanSpace ℝ (Fin d), |∑ i, (w i-1)*|⟪x i,y⟫|^p| ≤ e*(∑ i, |⟪x i,y⟫|^p) := by
  intro y
  let F := ∑ i, |⟪x i,y⟫|^p
  have hf : 0 ≤ F := sum_nonneg (fun i _ => Real.rpow_nonneg (abs_nonneg _) _)
  rcases hf.eq_or_lt with hz | hpos
  · have hz' (i : Fin M) : |⟪x i,y⟫|^p = 0 := by
      have hi : |⟪x i,y⟫|^p ≤ F :=
        single_le_sum (f := fun j => |⟪x j,y⟫|^p)
          (fun j _ => Real.rpow_nonneg (abs_nonneg _) p) (mem_univ i)
      exact le_antisymm (hi.trans hz.symm.le) (Real.rpow_nonneg (abs_nonneg _) _)
    have hzero : (∑ i, (w i-1)*|⟪x i,y⟫|^p) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      rw [hz' i, mul_zero]
    change |∑ i, (w i-1)*|⟪x i,y⟫|^p| ≤ e*F
    rw [hzero, abs_zero, ← hz, mul_zero]
  let t := (W/F)^(1/p)
  have ht : 0 < t := Real.rpow_pos_of_pos (div_pos hW hpos) _
  have hscale : t^p*F = W := by
    unfold t
    rw [← Real.rpow_mul (div_pos hW hpos).le, div_mul_cancel₀ _ hp.ne',
      Real.rpow_one, div_mul_cancel₀ _ hpos.ne']
  have hterm (i : Fin M) : |⟪x i,t • y⟫|^p = t^p*|⟪x i,y⟫|^p := by
    rw [real_inner_smul_right,abs_mul,abs_of_pos ht,Real.mul_rpow ht.le (abs_nonneg _)]
  have hlevel : (∑ i, |⟪x i,t • y⟫|^p) = W := by
    simp_rw [hterm]
    rw [← Finset.mul_sum]
    exact hscale
  have h := (div_le_iff₀ hW).mp (hd _ (hball _ hlevel.le) hlevel.le)
  have hsum : (∑ i, (w i-1)*|⟪x i,t • y⟫|^p) =
      t^p*(∑ i, (w i-1)*|⟪x i,y⟫|^p) := by
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro i _
    rw [hterm,mul_left_comm]
  rw [hsum,abs_mul,abs_of_nonneg (Real.rpow_nonneg ht.le _)] at h
  refine le_of_mul_le_mul_left ?_ (Real.rpow_pos_of_pos ht p)
  rw [mul_left_comm (t^p) e,show t^p*(∑ i, |⟪x i,y⟫|^p) = W from hscale]
  exact h

#print axioms grid_relative_all

/-- Choose the auxiliary exponent uniformly from p and sigma. -/
theorem grid_lewis_relative_param (H : ∀ M d, AnalyticStageContract M d)
    (p sigma : ℝ) (hp : 2 < p) (hs : 0 < sigma) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ (M d : ℕ) (C : Type u) [Fintype C]
        (x : Fin M → EuclideanSpace ℝ (Fin d)) (cost : C → Fin M → ℝ)
        (W : ℝ), 0 < M → 1 ≤ W →
        (∀ i, ‖x i‖ ≤ 1) → (Fintype.card C : ℝ) ≤ (M:ℝ)/128 →
        (∀ y : EuclideanSpace ℝ (Fin d), (∑ i, |⟪x i,y⟫|^p) ≤ W → ‖y‖ ≤ 1) →
        ∃ w : Fin M → ℝ, (∀ i, 0 ≤ w i ∧ w i ≤ 2) ∧
          4*((univ.filter (fun i : Fin M => w i ≠ 0)).card) ≤ 3*M ∧
          (∀ j, (∑ i, w i*cost j i) = ∑ i, cost j i) ∧
          ∀ y : EuclideanSpace ℝ (Fin d), |∑ i, (w i-1)*|⟪x i,y⟫|^p| ≤
            K*W^(-(1/(2+sigma)))*(∑ i, |⟪x i,y⟫|^p) := by
  let a := min ((p/2-1)/2) (sigma/4)
  have ha : 0 < a := lt_min (by linarith) (by linarith)
  have hk : 0 < p/2-1-a := by
    have h : a ≤ (p/2-1)/2 := min_le_left _ _
    linarith
  have hsig : 2*a < sigma := by
    have h : a ≤ sigma/4 := min_le_right _ _
    linarith
  obtain ⟨K,hK,hr⟩ := pgm_euclidean_reduction_param.{u} H a p sigma ha hk hsig
  refine ⟨K,hK,?_⟩
  intro M d C _ x cost W hM hW hx hc hb
  obtain ⟨w,hw,hcard,hcost,hd⟩ := hr M d C x cost W hM hW hx hc
  exact ⟨w,hw,hcard,hcost,grid_relative_all x w p W _ (by linarith only [hp])
    (by linarith only [hW]) hb hd⟩

#print axioms grid_lewis_relative_param
end PTPairedGrid

