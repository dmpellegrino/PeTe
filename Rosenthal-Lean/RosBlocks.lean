import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.Linarith

open Finset
namespace RosBlocks

variable {X : Type} [Fintype X] [DecidableEq X] {m d : ℕ} {q : ℝ}

omit [Fintype X] in
theorem block_power (z : X → ℝ) (hz : ∀ i, 0 ≤ z i) (hq : 1 ≤ q)
    (s : Finset X) :
    ∑ i ∈ s, z i ^ q ≤ (∑ i ∈ s, z i) ^ q := by
  induction s using Finset.induction_on with
  | empty => simp [Real.zero_rpow (show q ≠ 0 by linarith)]
  | @insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact (add_le_add (le_refl (z a ^ q)) ih).trans
      (Real.add_rpow_le_rpow_add (hz a) (sum_nonneg fun i _ => hz i) hq)

/-- A partition is encoded by assigning each coordinate its block index.
    No restriction on block sizes is needed for the lower estimate. -/
theorem single_lower (z : X → ℝ) (hz : ∀ i, 0 ≤ z i)
    (hq : 1 ≤ q) (hm : 0 < m) (g : X → Fin m) :
    (1 / 2 : ℝ) * ((∑ i, z i ^ q) + (m : ℝ) ^ (1 - q) * (∑ i, z i) ^ q) ≤
      ∑ j, (∑ i ∈ univ.filter (fun i => g i = j), z i) ^ q := by
  let a := fun j => ∑ i ∈ univ.filter (fun i => g i = j), z i
  have h₁ : ∑ i, z i ^ q ≤ ∑ j, a j ^ q := by
    rw [← sum_fiberwise univ g (fun i => z i ^ q)]
    exact sum_le_sum fun j _ => block_power z hz hq _
  have h₂ : (m : ℝ) ^ (1 - q) * (∑ i, z i) ^ q ≤ ∑ j, a j ^ q := by
    have hp : (0 : ℝ) < m := by exact_mod_cast hm
    rw [← neg_sub q 1, Real.rpow_neg hp.le, inv_mul_le_iff₀ (Real.rpow_pos_of_pos hp _)]
    have h := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg univ (f := a) hq
      (fun _ _ => sum_nonneg fun i _ => hz i)
    have he : ∑ j, a j = ∑ i, z i := sum_fiberwise univ g z
    rwa [he, card_univ, Fintype.card_fin] at h
  change _ ≤ ∑ j, a j ^ q
  linarith only [h₁, h₂]

/-- Lower half of equation (2.4), for any indexed family of partitions. -/
theorem partition_lower (z : X → ℝ) (hz : ∀ i, 0 ≤ z i)
    (hq : 1 ≤ q) (hm : 0 < m) (hd : 0 < d) (g : Fin d → X → Fin m) :
    (1 / 2 : ℝ) * ((∑ i, z i ^ q) + (m : ℝ) ^ (1 - q) * (∑ i, z i) ^ q) ≤
      (1 / (d : ℝ)) * ∑ t, ∑ j, (∑ i ∈ univ.filter (fun i => g t i = j), z i) ^ q := by
  have hp : (0 : ℝ) < d := by exact_mod_cast hd
  rw [one_div (d : ℝ), le_inv_mul_iff₀ hp]
  simpa only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] using
    (sum_le_sum (s := univ) fun t _ => single_lower z hz hq hm (g t))

#print axioms partition_lower
end RosBlocks
