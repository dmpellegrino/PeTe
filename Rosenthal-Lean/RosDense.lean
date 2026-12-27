import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

open Finset
namespace RosDense
variable {X L : Type} [Fintype X] [Fintype L] {m d b : ℕ} {q C : ℝ}

private lemma minkowski (f : Fin b → L → ℝ) (hf : ∀ k j, 0 ≤ f k j)
    (hq : 1 ≤ q) (s : Finset (Fin b)) :
    (∑ j, (∑ k ∈ s, f k j) ^ q) ^ (1 / q) ≤
      ∑ k ∈ s, (∑ j, f k j ^ q) ^ (1 / q) := by
  have hp := lt_of_lt_of_le zero_lt_one hq
  induction s using Finset.induction_on with
  | empty => simp [Real.zero_rpow hp.ne', Real.zero_rpow (inv_pos.mpr hp).ne']
  | @insert k s hk ih =>
    simp only [sum_insert hk]
    refine le_trans (Real.Lp_add_le_of_nonneg univ (f := f k)
      (g := fun j => ∑ l ∈ s, f l j) hq (fun j _ => hf k j)
      (fun j _ => sum_nonneg fun l _ => hf l j)) ?_
    exact add_le_add le_rfl ih

private lemma power_sum {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hq : 1 ≤ q) :
    (a+b)^q ≤ (2:ℝ)^(q-1) * (a^q + b^q) := by
  exact_mod_cast NNReal.rpow_add_le_mul_rpow_add_rpow ⟨a, ha⟩ ⟨b, hb⟩ hq

theorem upper (S : L → Finset X) (hq : 1 < q) (hm : 0 < m) (hd : 0 < d) (hC : 0 ≤ C)
    (sparse : ∀ y : X → ℝ, (∀ i, 0 ≤ y i) → (univ.filter fun i => 0 < y i).card ≤ m →
      (∑ l, (∑ i ∈ S l, y i)^q)^(1/q) ≤ C * (d:ℝ)^(1/q) * (∑ i, y i^q)^(1/q))
    (z : X → ℝ) (hz : ∀ i, 0 ≤ z i) (y : Fin b → X → ℝ)
    (hy : ∀ l i, 0 ≤ y l i) (hs : ∀ l, (univ.filter fun i => 0 < y l i).card ≤ m)
    (he : ∀ i, z i = ∑ l, y l i)
    (hn : ∑ l, (∑ i, y l i ^ q)^(1/q) ≤
      (∑ i, z i ^ q)^(1/q) + (m:ℝ)^(1/q-1)*(∑ i,z i)) :
    (1/(d:ℝ)) * (∑ l, (∑ i ∈ S l, z i)^q) ≤
      C^q * (2:ℝ)^(q-1) * ((∑ i, z i^q) + (m:ℝ)^(1-q)*(∑ i,z i)^q) := by
  have hp := lt_trans zero_lt_one hq
  let U := ∑ l, (∑ i ∈ S l, z i)^q
  let V := ∑ i, z i^q
  let W := ∑ i, z i
  have hu : 0 ≤ U := sum_nonneg fun l _ => Real.rpow_nonneg (sum_nonneg fun i _ => hz i) _
  have hv : 0 ≤ V := sum_nonneg fun i _ => Real.rpow_nonneg (hz i) _
  have hw : 0 ≤ W := sum_nonneg fun i _ => hz i
  let f := fun k l => ∑ i ∈ S l, y k i
  have hf : ∀ k l, 0 ≤ f k l := fun k l => sum_nonneg fun i _ => hy k i
  have hf' (l : L) : ∑ i ∈ S l, z i = ∑ k, f k l := by
    simp_rw [he]
    exact sum_comm
  have h : U^(1/q) ≤ C * (d:ℝ)^(1/q) * (V^(1/q) + (m:ℝ)^(1/q-1)*W) := by
    unfold U
    simp_rw [hf']
    refine (minkowski f hf hq.le univ).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hn (by positivity))
    rw [Finset.mul_sum]
    exact sum_le_sum fun k _ => sparse (y k) (hy k) (hs k)
  have hd' : 0 < (d:ℝ) := by positivity
  have hm' : 0 < (m:ℝ) := by positivity
  have hr := Real.rpow_le_rpow (Real.rpow_nonneg hu _) h hp.le
  rw [one_div, Real.rpow_inv_rpow hu hp.ne',
    Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow hC (by positivity),
    Real.rpow_inv_rpow hd'.le hp.ne'] at hr
  have ht := power_sum (Real.rpow_nonneg hv (1/q))
    (mul_nonneg (Real.rpow_nonneg hm'.le (1/q-1)) hw) hq.le
  rw [one_div, Real.rpow_inv_rpow hv hp.ne', Real.mul_rpow (by positivity) hw,
    ← Real.rpow_mul hm'.le, show (q⁻¹-1)*q = 1-q by rw [sub_mul, inv_mul_cancel₀ hp.ne', one_mul]] at ht
  rw [one_div, inv_mul_le_iff₀ hd']
  refine hr.trans ((mul_le_mul_of_nonneg_left ht (by positivity)).trans ?_)
  change _ ≤ (d:ℝ) * (C^q * (2:ℝ)^(q-1) * (V + (m:ℝ)^(1-q)*W^q))
  exact le_of_eq (by ring)

#print axioms upper
end RosDense
