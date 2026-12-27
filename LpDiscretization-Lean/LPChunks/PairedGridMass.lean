import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Finset.Union
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

open scoped BigOperators

namespace PTPairedGrid
open Finset

noncomputable def pgm_profileCost {J : Type*} [Fintype J]
    (L : J → ℝ) (nu : J → ℕ) : ℝ :=
  ∑ j, (nu j:ℝ)*L j

noncomputable def pgm_threshold {J : Type*} [Fintype J]
    (L : J → ℝ) (nu : J → ℕ) : ℝ :=
  Real.sqrt (32*pgm_profileCost L nu)

noncomputable def pgm_gridRecords {I R J : Type*} [Fintype I]
    (F : I → Finset R) (nu : R → J → ℕ) : Finset R := by
  classical
  exact (univ.biUnion F).filter (fun r => nu r ≠ 0)

theorem pgm_grid_record_mem {I R J : Type*} [Fintype I]
    (F : I → Finset R) (nu : R → J → ℕ) (i : I) (r : R)
    (h : r ∈ F i) (hn : nu r ≠ 0) :
    r ∈ pgm_gridRecords F nu := by
  classical
  unfold pgm_gridRecords
  exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨i,mem_univ i,h⟩,hn⟩

/-- Each distinct dictionary record is charged once, even when several
roots produce the same record. -/
theorem pgm_union_mass_le {A B : Type*} [DecidableEq B]
    (S : Finset A) (f : A → Finset B) (w : B → ℝ) (hw : ∀ x, 0 ≤ w x) :
    ∑ x ∈ S.biUnion f, w x ≤ ∑ a ∈ S, ∑ x ∈ f a, w x := by
  have e : S.biUnion f = (S.sigma f).image Sigma.snd := by
    ext x
    simp [mem_biUnion]
  rw [e, Finset.sum_sigma' S f (fun _ x => w x)]
  exact Finset.sum_image_le_of_nonneg fun x _ => hw x

theorem pgm_nonzero_profile_charge {J : Type*} [Fintype J]
    (L : J → ℝ) (nu : J → ℕ) (A : ℝ)
    (hA : 0 ≤ A) (hL : ∀ j, A ≤ L j) (hnu : nu ≠ 0) :
    A ≤ pgm_profileCost L nu := by
  classical
  have hex : ∃ j, nu j ≠ 0 := by
    by_contra hn
    apply hnu
    funext j
    exact not_ne_iff.mp (fun hj => hn ⟨j,hj⟩)
  obtain ⟨j,hj⟩ := hex
  have hj1 : (1 : ℝ) ≤ (nu j : ℝ) := by
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hj)
  have hn (k : J) : 0 ≤ (nu k : ℝ)*L k :=
    mul_nonneg (Nat.cast_nonneg _) (hA.trans (hL k))
  calc
    A ≤ L j := hL j
    _ ≤ (nu j : ℝ)*L j := by
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right hj1 (hA.trans (hL j))
    _ ≤ pgm_profileCost L nu := by
      unfold pgm_profileCost
      exact Finset.single_le_sum (fun k _ => hn k) (Finset.mem_univ j)

/-- Each grid cell contributes at most M times its discard charge.
This includes the exact denominator 16 in the coloring lemma. -/
theorem pgm_cell_threshold_mass {I R J : Type*} [Fintype I] [Fintype J]
    (F : I → Finset R) (nu : R → J → ℕ) (L : J → ℝ)
    (A : ℝ) (hA : 0 ≤ A) (hL : ∀ j, A ≤ L j)
    (hf : ∀ i, ∑ r ∈ F i, Real.exp (-pgm_profileCost L (nu r)) ≤ 1) :
    (∑ r ∈ pgm_gridRecords F nu, Real.exp (-(pgm_threshold L (nu r))^2/16)) ≤
      (Fintype.card I : ℝ)*Real.exp (-A) := by
  classical
  let H := pgm_gridRecords F nu
  have hmem (r : R) : r ∈ H ↔ r ∈ univ.biUnion F ∧ nu r ≠ 0 := by
    simp only [H, pgm_gridRecords, mem_filter]
  have hsub : H ⊆ univ.biUnion F := fun {r} hr => ((hmem r).mp hr).1
  have hnz (r : R) (hr : r ∈ H) : nu r ≠ 0 := ((hmem r).mp hr).2
  have hc (r : R) (hr : r ∈ H) : A ≤ pgm_profileCost L (nu r) :=
    pgm_nonzero_profile_charge L (nu r) A hA hL (hnz r hr)
  have hmass : (∑ r ∈ H, Real.exp (-pgm_profileCost L (nu r))) ≤
      (Fintype.card I : ℝ) := by
    calc
      _ ≤ ∑ r ∈ univ.biUnion F, Real.exp (-pgm_profileCost L (nu r)) :=
        sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => (Real.exp_pos _).le)
      _ ≤ ∑ i, ∑ r ∈ F i, Real.exp (-pgm_profileCost L (nu r)) :=
        pgm_union_mass_le _ _ _ (fun _ => (Real.exp_pos _).le)
      _ ≤ ∑ _i : I, (1 : ℝ) := sum_le_sum (fun i _ => hf i)
      _ = _ := by simp
  change (∑ r ∈ H, Real.exp (-(pgm_threshold L (nu r))^2/16)) ≤ _
  calc
    _ ≤ ∑ r ∈ H, Real.exp (-pgm_profileCost L (nu r))*Real.exp (-A) := by
      apply sum_le_sum
      intro r hr
      unfold pgm_threshold
      rw [Real.sq_sqrt (mul_nonneg (by norm_num) (hA.trans (hc r hr))),← Real.exp_add]
      apply Real.exp_le_exp.mpr
      linarith only [hc r hr]
    _ = (∑ r ∈ H, Real.exp (-pgm_profileCost L (nu r)))*Real.exp (-A) := by
      rw [Finset.sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hmass (Real.exp_pos _).le

noncomputable def pgm_discardWeight (k : ℕ) : ℝ := 1/((k:ℝ)+1)^2

theorem pgm_discard_weight_sum (m : ℕ) : (∑ i : Fin m, pgm_discardWeight i.val) ≤ 2 := by
  rw [Fin.sum_univ_eq_sum_range pgm_discardWeight]
  have aux (n : ℕ) :
      (∑ i ∈ Finset.range n, pgm_discardWeight i) ≤ 2-2/((n:ℝ)+1) := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [Finset.sum_range_succ,Nat.cast_succ]
      refine (add_le_add ih (le_refl (pgm_discardWeight n))).trans ?_
      unfold pgm_discardWeight
      field_simp
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
  exact (aux m).trans (sub_le_self _ (by positivity))

noncomputable def pgm_gridDiscard {l v : ℕ} (n : ℕ) (b : Fin l × Fin v) : ℝ :=
  (1/(512*(n:ℝ)))*pgm_discardWeight b.1.val*pgm_discardWeight b.2.val

theorem pgm_grid_discard_sum (l v n : ℕ) (hn : 0 < n) :
    (n:ℝ)*(∑ b : Fin l × Fin v, pgm_gridDiscard n b) ≤ 1/128 := by
  have hpos (m : ℕ) : 0 ≤ ∑ i : Fin m, pgm_discardWeight i.val := by
    unfold pgm_discardWeight
    positivity
  unfold pgm_gridDiscard
  rw [Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum]
  calc
    _ ≤ (n:ℝ)*(1/(512*(n:ℝ))*2*2) := by
      have hl := pgm_discard_weight_sum l
      have hv := pgm_discard_weight_sum v
      have h0 := hpos l
      have h1 := hpos v
      gcongr
    _ = _ := by field_simp; ring

/-- The total grid budget does not depend on how many heights or
resolutions are used. -/
theorem pgm_common_grid_threshold_mass {I R : Type*} [Fintype I]
    {n : ℕ} (l v : ℕ) (hn : 0 < n)
    (F : Fin l × Fin v → I → Finset R) (nu : R → Fin n → ℕ)
    (L : Fin l × Fin v → Fin n → ℝ)
    (hL : ∀ b j, -Real.log (pgm_gridDiscard n b) ≤ L b j)
    (hF : ∀ b i, ∑ r ∈ F b i, Real.exp (-pgm_profileCost (L b) (nu r)) ≤ 1) :
    (∑ b, ∑ r ∈ pgm_gridRecords (F b) nu,
      Real.exp (-(pgm_threshold (L b) (nu r))^2/16)) ≤ (Fintype.card I:ℝ)/64 := by
  classical
  have hd (b : Fin l × Fin v) : 0 < pgm_gridDiscard n b := by
    unfold pgm_gridDiscard pgm_discardWeight
    positivity
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hsum : (∑ b : Fin l × Fin v, pgm_gridDiscard n b) ≤ 1/64 := by
    have h0 : 0 ≤ ∑ b : Fin l × Fin v, pgm_gridDiscard n b :=
      sum_nonneg (fun b _ => (hd b).le)
    exact (le_mul_of_one_le_left h0 hn1).trans
      ((pgm_grid_discard_sum l v n hn).trans (by norm_num))
  have h1 (b : Fin l × Fin v) : pgm_gridDiscard n b ≤ 1 :=
    (single_le_sum (fun c _ => (hd c).le) (mem_univ b)).trans
      (hsum.trans (by norm_num))
  have ha (b : Fin l × Fin v) : 0 ≤ -Real.log (pgm_gridDiscard n b) :=
    neg_nonneg.mpr (Real.log_nonpos (hd b).le (h1 b))
  have hc (b : Fin l × Fin v) :
      (∑ r ∈ pgm_gridRecords (F b) nu, Real.exp (-(pgm_threshold (L b) (nu r))^2/16)) ≤
        (Fintype.card I:ℝ)*pgm_gridDiscard n b := by
    have h := pgm_cell_threshold_mass (F b) nu (L b) (-Real.log (pgm_gridDiscard n b))
      (ha b) (hL b) (hF b)
    rwa [neg_neg,Real.exp_log (hd b)] at h
  calc
    _ ≤ ∑ b, (Fintype.card I:ℝ)*pgm_gridDiscard n b := sum_le_sum (fun b _ => hc b)
    _ = (Fintype.card I:ℝ)*(∑ b, pgm_gridDiscard n b) := by rw [mul_sum]
    _ ≤ _ := by
      simpa only [mul_one_div,mul_one] using
        mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg (Fintype.card I))

#print axioms pgm_grid_record_mem
#print axioms pgm_union_mass_le
#print axioms pgm_nonzero_profile_charge
#print axioms pgm_cell_threshold_mass
#print axioms pgm_discard_weight_sum
#print axioms pgm_grid_discard_sum
#print axioms pgm_common_grid_threshold_mass

end PTPairedGrid

