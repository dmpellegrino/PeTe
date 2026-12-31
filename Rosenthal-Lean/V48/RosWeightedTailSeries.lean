import RosWeightedRankBlocks
open Finset
namespace RosWeighted

noncomputable def tailSeriesConstant (p : ℝ) : ℝ :=
  4^(1/(p/(p-1))) / (1-(2:ℝ)^(-(1/(p/(p-1)))))

/-- Complete numerical dyadic grouping estimate from the large-entry proof.
L denotes normalized lengths, and P the list p-moments. -/
theorem dyadic_tail_series (N : ℕ) (p : ℝ) (hp : 1 < p)
    (L P : ℕ → ℝ) (hL : ∀ j, 0 ≤ L j) (hP : ∀ j, 0 ≤ P j)
    (hm : Antitone L) (hb : ∑ j ∈ range (2^N), (L j)^(1/(p-1)) ≤ 1) :
    ∑ a ∈ range N, ((2:ℝ)^(a+1))^(1/(p/(p-1))) *
        (∑ j ∈ Ico (2^a) (2^N), L j*P j)^(1/p) ≤
      tailSeriesConstant p*(∑ j ∈ range (2^N), P j)^(1/p) := by
  classical
  let β := 1/p
  let α := 1/(p/(p-1))
  let θ := 1/(p-1)
  let K := 1/(1-(2:ℝ)^(-α))
  let Ps := fun b : ℕ => ∑ j ∈ Ico (2^b) (2^(b+1)), P j
  let B := fun b : ℕ => L (2^b)*Ps b
  have hp0 : 0 < p := by linarith
  have hβ : 0 < β := by dsimp [β]; positivity
  have hα : 0 < α := div_pos one_pos (div_pos hp0 (by linarith))
  have hθ : 0 < θ := div_pos one_pos (by linarith)
  have hK : 0 ≤ K := one_div_nonneg.mpr (sub_nonneg.mpr
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith : -α<0)).le)
  have hPs : ∀ b, 0 ≤ Ps b := fun b => sum_nonneg fun j _ => hP j
  have hB : ∀ b, 0 ≤ B b := fun b => mul_nonneg (hL _) (hPs b)
  have hPsum : ∑ b ∈ range N, Ps b ≤ ∑ j ∈ range (2^N), P j := by
    change (∑ b ∈ range N, ∑ j ∈ Ico (2^b) (2^(b+1)), P j) ≤ _
    rw [← Nat.Ico_zero_eq_range, ← dyadic_shells P 0 N (Nat.zero_le _)]
    apply sum_le_sum_of_subset_of_nonneg _ (fun j _ _ => hP j)
    intro j hj
    exact mem_Ico.mpr ⟨Nat.zero_le _,(mem_Ico.mp hj).2⟩
  have hbudget : ∑ b ∈ range N, ((2:ℝ)^(b+1))*(L (2^b))^θ ≤ 4 := by
    have hf : ∀ j, 0 ≤ (L j)^θ := fun j => Real.rpow_nonneg (hL j) _
    have hmono : Antitone (fun j => (L j)^θ) :=
      fun i j hij => Real.rpow_le_rpow (hL j) (hm hij) hθ.le
    calc
      _ ≤ ∑ b ∈ range (N+1), ((2:ℝ)^(b+1))*(L (2^b))^θ :=
        sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun b _ _ => mul_nonneg (by positivity) (hf _))
      _ ≤ 4*∑ j ∈ range (2^N), (L j)^θ := dyadic_block_budget _ hf hmono N
      _ ≤ _ := by dsimp [θ] at *; linarith
  have hmajor : ∑ a ∈ range N, ((2:ℝ)^(a+1))^α *
        (∑ j ∈ Ico (2^a) (2^N), L j*P j)^β ≤
      ∑ a ∈ range N, ((2:ℝ)^(a+1))^α *
        (∑ b ∈ (range N).filter (fun b => a ≤ b), B b)^β := by
    apply sum_le_sum
    intro a ha
    have he : (range N).filter (fun b => a ≤ b) = Ico a N := by
      ext b; simp [and_comm]
    rw [he]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact Real.rpow_le_rpow (sum_nonneg fun j _ => mul_nonneg (hL j) (hP j))
      (dyadic_shell_majorization L P hP hm a N (mem_range.mp ha).le) hβ.le
  have hholder := block_holder (range N) p hp (fun b => (2:ℝ)^(b+1))
    (fun b => L (2^b)) Ps (fun _ => by positivity) (fun b => hL _) hPs
  have hps : 0 ≤ ∑ b ∈ range N, Ps b := sum_nonneg fun b _ => hPs b
  have hbs : 0 ≤ ∑ b ∈ range N, ((2:ℝ)^(b+1))*(L (2^b))^θ :=
    sum_nonneg fun b _ => mul_nonneg (by positivity) (Real.rpow_nonneg (hL _) _)
  change (∑ a ∈ range N, ((2:ℝ)^(a+1))^α *
        (∑ j ∈ Ico (2^a) (2^N), L j*P j)^β) ≤ _
  calc
    _ ≤ _ := hmajor
    _ ≤ K*∑ b ∈ range N, ((2:ℝ)^(b+1))^α*(B b)^β :=
      dyadic_tail_blocks N p hp B hB
    _ ≤ K*((∑ b ∈ range N, Ps b)^β *
          (∑ b ∈ range N, ((2:ℝ)^(b+1))*(L (2^b))^θ)^α) :=
      mul_le_mul_of_nonneg_left hholder hK
    _ ≤ K*((∑ j ∈ range (2^N), P j)^β * (4:ℝ)^α) :=
      mul_le_mul_of_nonneg_left (mul_le_mul (Real.rpow_le_rpow hps hPsum hβ.le)
        (Real.rpow_le_rpow hbs hbudget hα.le) (Real.rpow_nonneg hbs _) (Real.rpow_nonneg (sum_nonneg fun j _ => hP j) _)) hK
    _ = _ := by dsimp [K,α,β,tailSeriesConstant]; ring

#print axioms dyadic_tail_series
end RosWeighted
