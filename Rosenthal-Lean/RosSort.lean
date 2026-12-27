import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
open Finset Real

namespace RosSort
variable {m b : ℕ} {q : ℝ}

lemma next_block (hm : 0 < m) (hq : 1 < q) (u v : Fin m → ℝ)
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i) (h : ∀ i j, v i ≤ u j) :
    (∑ i, v i ^ q)^(1/q) ≤ (m:ℝ)^(1/q-1) * ∑ i, u i := by
  have hq' : 0 < q := zero_lt_one.trans hq
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have hp : 0 ≤ (∑ i, u i) / m := div_nonneg (sum_nonneg fun i _ => hu i) hm'.le
  have hle (i : Fin m) : v i ≤ (∑ j, u j) / m := by
    rw [le_div_iff₀ hm', mul_comm]
    simpa using sum_le_sum (s := univ) (fun j _ => h i j)
  have hsum : (∑ i, v i ^ q) ≤ (m:ℝ) * ((∑ j, u j) / m)^q := by
    simpa using sum_le_sum (s := univ)
      (fun i _ => Real.rpow_le_rpow (hv i) (hle i) hq'.le)
  refine (Real.rpow_le_rpow (sum_nonneg (fun i _ => rpow_nonneg (hv i) q))
    hsum (by positivity : 0 ≤ 1/q)).trans_eq ?_
  rw [mul_rpow hm'.le (rpow_nonneg hp _), ← rpow_mul hp, mul_one_div_cancel hq'.ne',
    rpow_one, rpow_sub_one hm'.ne']
  ring

lemma ordered (z : Fin m × Fin (b+1) → ℝ) :
    ∃ e : Fin (b+1) × Fin m ≃ Fin m × Fin (b+1),
      ∀ (l : Fin b) (i j : Fin m), z (e (l.succ, i)) ≤ z (e (l.castSucc, j)) := by
  let f : Fin ((b+1)*m) ≃ Fin m × Fin (b+1) :=
    finProdFinEquiv.symm.trans (Equiv.prodComm _ _)
  let t := fun k => -z (f k)
  refine ⟨finProdFinEquiv.trans ((Tuple.sort t).trans f), ?_⟩
  intro l i j
  have hh : finProdFinEquiv (l.castSucc, j) ≤ finProdFinEquiv (l.succ, i) := by
    rw [Fin.le_def, finProdFinEquiv_apply_val, finProdFinEquiv_apply_val]
    change j.val + m * l.val ≤ i.val + m * (l.val + 1)
    rw [Nat.mul_add, Nat.mul_one]
    omega
  exact neg_le_neg_iff.mp (Tuple.monotone_sort t hh)

/-- Split the coordinates into decreasing groups of m positions. -/
theorem decompose (hm : 0 < m) (hb : 0 < b) (hq : 1 < q)
    (z : Fin m × Fin b → ℝ) (hz : ∀ i, 0 ≤ z i) :
    ∃ y : Fin b → Fin m × Fin b → ℝ, (∀ l i, 0 ≤ y l i) ∧
      (∀ l, (univ.filter fun i => y l i ≠ 0).card ≤ m) ∧
      (∀ i, z i = ∑ l, y l i) ∧
      (∑ l, (∑ i, y l i ^ q)^(1/q)) ≤
        (∑ i, z i ^ q)^(1/q) + (m:ℝ)^(1/q-1) * (∑ i, z i) := by
  cases b with
  | zero => exact (Nat.lt_irrefl _ hb).elim
  | succ b =>
    have hq' := zero_lt_one.trans hq
    obtain ⟨e, he⟩ := ordered z
    let u := fun l i => z (e (l,i))
    let y := fun (l : Fin (b+1)) (x : Fin m × Fin (b+1)) =>
      if (e.symm x).1 = l then z x else 0
    have hy (l x) : 0 ≤ y l x := by
      unfold y
      split
      · exact hz _
      · exact le_rfl
    refine ⟨y, hy, ?_, ?_, ?_⟩
    · intro l
      have hs : (univ.filter fun i => y l i ≠ 0) ⊆
          univ.image (fun i : Fin m => e (l,i)) := by
        intro x hx
        have hl : (e.symm x).1 = l := by
          by_contra hn
          exact (mem_filter.mp hx).2 (if_neg hn)
        exact mem_image.mpr ⟨(e.symm x).2, mem_univ _, by rw [← hl]; simp⟩
      exact (card_le_card hs).trans (card_image_le.trans (by simp))
    · intro x
      simp [y]
    · have hs (l) : (∑ x, y l x ^ q) = ∑ i, u l i ^ q := by
        rw [← e.sum_comp (fun x => y l x ^ q), Fintype.sum_prod_type]
        simp only [y, e.symm_apply_apply]
        rw [Finset.sum_eq_single l]
        · simp [u]
        · intro k _ hk
          simp [hk, Real.zero_rpow hq'.ne']
        · simp
      have hhead : (∑ x, y 0 x ^ q)^(1/q) ≤ (∑ x, z x ^ q)^(1/q) := by
        refine rpow_le_rpow (sum_nonneg (fun x _ => rpow_nonneg (hy _ x) q))
          (sum_le_sum fun x _ => rpow_le_rpow (hy _ x) ?_ hq'.le) (by positivity)
        unfold y
        split
        · exact le_rfl
        · exact hz _
      have htail (l : Fin b) :
          (∑ x, y l.succ x ^ q)^(1/q) ≤ (m:ℝ)^(1/q-1) * ∑ i, u l.castSucc i := by
        rw [hs]
        exact next_block hm hq _ _ (fun _ => hz _) (fun _ => hz _) (he l)
      have hsum : (∑ l : Fin b, ∑ i, u l.castSucc i) ≤ ∑ x, z x := by
        rw [← e.sum_comp z, Fintype.sum_prod_type, Fin.sum_univ_castSucc]
        exact le_add_of_nonneg_right (sum_nonneg fun i _ => hz _)
      rw [Fin.sum_univ_succ]
      apply add_le_add hhead
      refine (sum_le_sum fun l _ => htail l).trans ?_
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left hsum (by positivity)

#print axioms decompose
end RosSort
