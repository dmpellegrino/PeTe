import LPChunks.PairedGridNumeric
import LPChunks.SimultaneousListsParam

open scoped BigOperators RealInnerProductSpace

namespace PTPairedGrid
open Finset PTGraphs PTHeight PTPaired.BandSum
universe u
set_option maxHeartbeats 1200000

/-- The Euclidean localized lists discharge all realization hypotheses of
the assembled grid. The constant is independent of the dimension, row
count, cost family and level. -/
theorem pgm_euclidean_reduction_param (H : ∀ M d, AnalyticStageContract M d) (a p sigma : ℝ)
    (ha : 0 < a) (hk : 0 < p/2-1-a) (hs : 2*a < sigma) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ (M d : ℕ) (C : Type u) [Fintype C]
        (x : Fin M → EuclideanSpace ℝ (Fin d)) (cost : C → Fin M → ℝ)
        (W : ℝ), 0 < M → 1 ≤ W →
        (∀ i, ‖x i‖ ≤ 1) → (Fintype.card C : ℝ) ≤ (M:ℝ)/128 →
        ∃ w : Fin M → ℝ, (∀ i, 0 ≤ w i ∧ w i ≤ 2) ∧
          4*((univ.filter (fun i : Fin M => w i ≠ 0)).card) ≤ 3*M ∧
          (∀ j, (∑ i, w i*cost j i) = ∑ i, cost j i) ∧
          ∀ y : EuclideanSpace ℝ (Fin d), ‖y‖ ≤ 1 →
            (∑ i, |⟪x i,y⟫|^p) ≤ W →
              |∑ i, (w i-1)*|⟪x i,y⟫|^p|/W ≤ K*W^(-(1/(2+sigma))) := by
  classical
  let n := ⌈1/a⌉₊
  have hn : 0 < n := Nat.ceil_pos.mpr (by positivity)
  have hp : 2 ≤ p := by linarith only [ha,hk]
  obtain ⟨c,hc,hc1,hmesh⟩ := pgm_localized_mesh_choice n
  let C0 := pgm_gridConstant a c p
  let beta := 1/(2+sigma)
  let delta := 1-2*beta*(1+a)
  let X0 := (2:ℝ)^a
  let rho := (2:ℝ)^(-(p/2-1-a))
  let T := Real.sqrt (256*(n:ℝ)*(2*C0)*pgm_bandEnergyConstant p)*
    c^(-1-a)*(X0/(X0-1))*Real.sqrt (4/(1-rho^2))
  let J0 := 8*(⌈p⌉₊:ℝ)*(4:ℝ)^p
  let A := T*(512:ℝ)^a*Real.sqrt (1+Real.log 3+1/delta)+J0/256+1
  refine ⟨max 0 A,le_max_left _ _,?_⟩
  intro M d C _ x cost W hM hW hx hcost
  let test : Finset (Fin M) → (Fin M → ℝ) → Prop := fun _ z =>
    ∃ y : EuclideanSpace ℝ (Fin d), ‖y‖ ≤ 1 ∧ z = (fun i => ⟪x i,y⟫)
  obtain ⟨v,hv⟩ := (pgm_assembled_column_grid (C := C) (M := M)
    test a c p sigma ha hc hc1 hk hs).2 W hW
  let V := Fin M × Fin (v+1)
  let h : V → ℝ := fun b => scalarDyadicResolution b.2.val*scalarDyadicHeight b.1.val
  let u : V → ℝ := fun b => c*scalarDyadicResolution b.2.val*scalarDyadicHeight b.1.val
  let ω : V → ℝ := fun b => pgm_gridDiscard n b
  have hτ (j : ℕ) : 0 < scalarDyadicResolution j := by
    unfold scalarDyadicResolution
    positivity
  have ht (j : ℕ) : 0 < scalarDyadicHeight j := by
    unfold scalarDyadicHeight
    positivity
  have hτ1 (j : ℕ) : scalarDyadicResolution j ≤ 1 := by
    unfold scalarDyadicResolution
    have hpow : 1 ≤ (2:ℝ)^j := one_le_pow₀ (by norm_num)
    apply (div_le_iff₀ (by positivity)).2
    simpa using one_le_mul_of_one_le_of_one_le (by norm_num : (1:ℝ) ≤ 256) hpow
  have ht1 (j : ℕ) : scalarDyadicHeight j ≤ 1 := by
    unfold scalarDyadicHeight
    apply (div_le_iff₀ (by positivity)).2
    simpa using (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := j))
  have hu (b : V) : 0 < u b :=
    mul_pos (mul_pos hc (hτ b.2.val)) (ht b.1.val)
  have hh (b : V) : 0 < h b := mul_pos (hτ b.2.val) (ht b.1.val)
  have hu1 (b : V) : u b ≤ 1 := by
    have hct : c*scalarDyadicResolution b.2.val ≤ 1 := by
      calc
        _ ≤ 1*scalarDyadicResolution b.2.val :=
          mul_le_mul_of_nonneg_right hc1 (hτ b.2.val).le
        _ = scalarDyadicResolution b.2.val := one_mul _
        _ ≤ 1 := hτ1 b.2.val
    calc
      u b ≤ 1*scalarDyadicHeight b.1.val :=
        mul_le_mul_of_nonneg_right hct (ht b.1.val).le
      _ = scalarDyadicHeight b.1.val := one_mul _
      _ ≤ 1 := ht1 b.1.val
  have hω (b : V) : 0 < ω b ∧ ω b ≤ 1/2 :=
    (pgm_localized_discard_inputs M (v+1) n hn).1 b
  have herr (b : V) : (5*(n:ℝ)+1)*u b ≤ (h b/2^(n+1))/2 :=
    (hmesh _ _ (hτ b.2.val) (ht b.1.val)).le
  obtain ⟨S,L,hkeep,hlocal,hlist⟩ :=
    simultaneous_localized_lists_param (H M d) x a p W u ω h hM ha hp hW hu hu1
      (fun b => (hω b).1) (fun b => (hω b).2) hx hh herr
  obtain ⟨w,hw,hcard,hcost',_,hdisc⟩ := hv L S cost hu1 hlocal hkeep hcost
    (by
      intro z hz _ hzW b
      obtain ⟨y,hy,rfl⟩ := hz
      obtain ⟨lists,hvalid,herr'⟩ := hlist y hy
        (hzW.trans (pgm_localized_moment_input W p hW hp))
      exact ⟨lists b,hvalid b,herr' b⟩)
  refine ⟨w,hw,hcard,hcost',?_⟩
  intro y hy hyW
  have habs (i : Fin M) : |⟪x i,y⟫| ≤ 1 :=
    (abs_real_inner_le_norm _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) hy).trans (hx i))
  have hd := hdisc (fun i => ⟪x i,y⟫) ⟨y,hy,rfl⟩ habs hyW
  change |∑ i, (w i-1)*|⟪x i,y⟫|^p|/W ≤ A*W^(-beta) at hd
  exact hd.trans (mul_le_mul_of_nonneg_right (le_max_right 0 A)
    (Real.rpow_nonneg (by linarith only [hW] : 0 ≤ W) _))

#print axioms pgm_euclidean_reduction_param

end PTPairedGrid

