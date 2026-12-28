import FarmerJohnson.InfiniteBlockFlatten

/-! Reserve the zeroth coordinate of actual real ℓ₁ for a smooth
cutoff and use any finite positive-coordinate tail for a test block.
The combined head-tail norm bound is exact enough for contractivity. -/
noncomputable section
open scoped BigOperators ENNReal
namespace FarmerJohnson.L1Smooth
open Summing BlockGluing

abbrev Vec (n : ℕ) := PiLp 1 (fun _ : Fin n => ℝ)

def tail (n : ℕ) (z : RealL1) : Vec n :=
  (WithLp.equiv 1 _).symm (fun i => z (i.val+1))

theorem tail_norm (n : ℕ) (z : RealL1) :
    ‖tail n z‖ = ∑ i : Fin n, ‖z (i.val+1)‖ := by
  rw [PiLp.norm_eq_of_L1]
  rfl

theorem head_tail_norm_le (n : ℕ) (z : RealL1) :
    ‖z 0‖ + ‖tail n z‖ ≤ ‖z‖ := by
  rw [tail_norm,← (norm_hasSum z).tsum_eq]
  have H := (norm_hasSum z).summable.sum_le_tsum (Finset.range (n+1)) (fun _ _ => norm_nonneg _)
  rw [Finset.sum_range_succ'] at H
  rw [← Finset.sum_range fun i => ‖z (i+1)‖]
  simpa only [add_comm] using H

def headCLM : RealL1 →L[ℝ] ℝ :=
  (show RealL1 →ₗ[ℝ] ℝ from
    { toFun := fun z => z 0
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }).mkContinuous 1 (fun z => by
        rw [one_mul]
        exact lp.norm_apply_le_norm (by norm_num) z 0)

def tailCLM (n : ℕ) : RealL1 →L[ℝ] Vec n :=
  (show RealL1 →ₗ[ℝ] Vec n from
    { toFun := tail n
      map_add' := by intro x y; apply (WithLp.equiv 1 _).injective; funext i; rfl
      map_smul' := by intro r x; apply (WithLp.equiv 1 _).injective; funext i; rfl }).mkContinuous 1
      (fun z => by
        rw [one_mul]
        exact (le_add_of_nonneg_left (norm_nonneg (z 0))).trans (head_tail_norm_le n z))

theorem headCLM_apply (z : RealL1) : headCLM z = z 0 := rfl

theorem tailCLM_apply (n : ℕ) (z : RealL1) (i : Fin n) : tailCLM n z i = z (i.val+1) := rfl

theorem head_tail_dist_le (n : ℕ) (x y : RealL1) :
    dist (headCLM x) (headCLM y) + dist (tailCLM n x) (tailCLM n y) ≤ dist x y := by
  simp only [dist_eq_norm,← map_sub]
  exact head_tail_norm_le n (x-y)

def chart (n : ℕ) (c : ℝ) (x : Vec n) : RealL1 :=
  lp.single 1 0 c + ∑ i : Fin n, lp.single 1 (i.val+1) (x i)

theorem chart_lipschitz (n : ℕ) (c : ℝ) : LipschitzWith 1 (chart n c) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [NNReal.coe_one,one_mul,dist_eq_norm,chart,chart,add_sub_add_left_eq_sub,
    ← Finset.sum_sub_distrib]
  simp_rw [← lp.single_sub]
  apply (norm_sum_le _ _).trans
  simp_rw [lp.norm_single (by norm_num : (0:ENNReal)<1)]
  rw [dist_eq_norm,PiLp.norm_eq_of_L1]
  rfl

theorem chart_head (n : ℕ) (c : ℝ) (x : Vec n) : headCLM (chart n c x) = c := by
  rw [headCLM_apply,chart,lp.coeFn_add,Pi.add_apply,lp.single_apply,Pi.single_eq_same,
    lp.coeFn_sum,Finset.sum_apply]
  have H : ∑ i : Fin n, (lp.single (E := fun _ : ℕ => ℝ) 1 (i.val+1) (x i)) 0 = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    exact lp.single_apply_ne _ _ _ (by omega)
  rw [H,add_zero]

theorem chart_tail (n : ℕ) (c : ℝ) (x : Vec n) : tailCLM n (chart n c x) = x := by
  apply (WithLp.equiv 1 _).injective
  funext i
  change tailCLM n (chart n c x) i = x i
  rw [tailCLM_apply,chart,lp.coeFn_add,Pi.add_apply,
    lp.single_apply_ne _ _ _ (by omega),zero_add,lp.coeFn_sum,Finset.sum_apply,
    Finset.sum_eq_single i]
  · rw [lp.single_apply,Pi.single_eq_same]
  · intro k hk hki
    apply lp.single_apply_ne
    intro h
    exact hki (Fin.ext (by omega))
  · simp

#print axioms FarmerJohnson.L1Smooth.tail_norm
#print axioms FarmerJohnson.L1Smooth.head_tail_norm_le
#print axioms FarmerJohnson.L1Smooth.head_tail_dist_le
#print axioms FarmerJohnson.L1Smooth.chart_lipschitz
#print axioms FarmerJohnson.L1Smooth.chart_head
#print axioms FarmerJohnson.L1Smooth.chart_tail
end FarmerJohnson.L1Smooth
