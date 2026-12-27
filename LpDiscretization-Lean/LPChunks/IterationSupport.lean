import LPChunks.IterationQuantitative
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

open scoped BigOperators

namespace PTIterationScale
open Finset
noncomputable section
local instance (priority := low) (P : Prop) : Decidable P := Classical.propDecidable P
set_option maxHeartbeats 1000000

/-- Reuse the strong-induction argument of CostIteration in the light
scalar closure, without importing the earlier alternative coloring path. -/
theorem iteration_half_exp (eta : ℝ) (h0 : 0 ≤ eta) (h1 : eta ≤ 1) :
    Real.exp (eta/2) ≤ 1+eta := by
  have hp : 0 < 1+eta := by linarith only [h0]
  have hinv : 0 < (1+eta)⁻¹ := inv_pos.mpr hp
  have hlog := Real.log_le_sub_one_of_pos hinv
  rw [Real.log_inv] at hlog
  have hi : (1+eta)⁻¹ ≤ 1-eta/2 := by
    rw [← one_div]
    apply (div_le_iff₀ hp).2
    nlinarith only [mul_nonneg h0 (sub_nonneg.mpr h1)]
  apply (Real.le_log_iff_exp_le hp).1
  linarith only [hlog, hi]

theorem iteration_finite_induction {X Y J : Type*}
    (size : X → ℕ) (K : ℕ) (moment : X → Y → ℝ)
    (cost : X → J → ℝ) (budget : X → ℝ)
    (hb : ∀ x, 0 ≤ budget x)
    (hm : ∀ x y, 0 ≤ moment x y)
    (hred : ∀ x, K < size x →
      ∃ z e, size z < size x ∧ 0 ≤ e ∧ e ≤ 1 ∧
        e+budget z ≤ budget x ∧
        (∀ y, (1-e)*moment x y ≤ moment z y ∧
          moment z y ≤ (1+e)*moment x y) ∧
        (∀ j, cost z j = cost x j)) :
    ∀ x, ∃ z, size z ≤ K ∧
      (∀ y, (1-budget x)*moment x y ≤ moment z y ∧
        moment z y ≤ Real.exp (budget x)*moment x y) ∧
      (∀ j, cost z j = cost x j) := by
  have aux : ∀ n : ℕ, ∀ x, size x = n → ∃ z, size z ≤ K ∧
      (∀ y, (1-budget x)*moment x y ≤ moment z y ∧
        moment z y ≤ Real.exp (budget x)*moment x y) ∧
      (∀ j, cost z j = cost x j) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro x hx
      by_cases hK : size x ≤ K
      · refine ⟨x, hK, ?_, fun _ => rfl⟩
        intro y
        constructor
        · have hh := mul_le_mul_of_nonneg_right
            (show 1-budget x ≤ 1 by linarith only [hb x]) (hm x y)
          simpa only [one_mul] using hh
        · have hp : 1 ≤ Real.exp (budget x) := by
            rw [← Real.exp_zero]
            exact Real.exp_le_exp.mpr (hb x)
          simpa only [one_mul] using mul_le_mul_of_nonneg_right hp (hm x y)
      · obtain ⟨z,e,hs,he,_he1,hcost,hstep,hc⟩ :=
          hred x (Nat.lt_of_not_ge hK)
        have hs' : size z < n := by rwa [← hx]
        obtain ⟨w,hw,hmw,hcw⟩ := ih (size z) hs' z rfl
        refine ⟨w,hw,?_,fun j => (hcw j).trans (hc j)⟩
        intro y
        constructor
        · by_cases hz : budget z ≤ 1
          · have hmul : (1-budget x) ≤ (1-budget z)*(1-e) := by
              nlinarith only [hcost, mul_nonneg (hb z) he]
            calc
              _ ≤ ((1-budget z)*(1-e))*moment x y :=
                mul_le_mul_of_nonneg_right hmul (hm x y)
              _ = (1-budget z)*((1-e)*moment x y) := by ring
              _ ≤ (1-budget z)*moment z y :=
                mul_le_mul_of_nonneg_left (hstep y).1 (sub_nonneg.mpr hz)
              _ ≤ _ := (hmw y).1
          · have hp : 1-budget x ≤ 0 := by linarith only [hcost, he, lt_of_not_ge hz]
            exact (mul_nonpos_of_nonpos_of_nonneg hp (hm x y)).trans (hm w y)
        · have hfactor : 1+e ≤ Real.exp e := by
            linarith only [Real.add_one_le_exp e]
          calc
            _ ≤ Real.exp (budget z)*moment z y := (hmw y).2
            _ ≤ Real.exp (budget z)*((1+e)*moment x y) :=
              mul_le_mul_of_nonneg_left (hstep y).2 (Real.exp_nonneg _)
            _ ≤ Real.exp (budget z)*(Real.exp e*moment x y) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hfactor (hm x y)) (Real.exp_nonneg _)
            _ = Real.exp (e+budget z)*moment x y := by rw [Real.exp_add]; ring
            _ ≤ _ := mul_le_mul_of_nonneg_right
              (Real.exp_le_exp.mpr hcost) (hm x y)
  intro x
  exact aux (size x) x rfl

/-- Quantitative conclusion of Theorem A in the abstract weighted
family model, conditional only on a size-decreasing local reduction
with the indicated potential. -/
theorem iteration_relative_induction {X Y J : Type*}
    (size : X → ℕ) (K : ℕ) (moment : X → Y → ℝ)
    (cost : X → J → ℝ) (budget : X → ℝ)
    (eta : ℝ) (he0 : 0 ≤ eta) (he1 : eta ≤ 1)
    (hb : ∀ x, 0 ≤ budget x) (hm : ∀ x y, 0 ≤ moment x y)
    (hred : ∀ x, K < size x →
      ∃ z e, size z < size x ∧ 0 ≤ e ∧ e ≤ 1 ∧
        e+budget z ≤ budget x ∧
        (∀ y, (1-e)*moment x y ≤ moment z y ∧
          moment z y ≤ (1+e)*moment x y) ∧
        (∀ j, cost z j = cost x j))
    (x : X) (hx : budget x ≤ eta/2) :
    ∃ z, size z ≤ K ∧
      (∀ y, (1-eta)*moment x y ≤ moment z y ∧
        moment z y ≤ (1+eta)*moment x y) ∧
      (∀ j, cost z j = cost x j) := by
  obtain ⟨z,hz,hM,hC⟩ := iteration_finite_induction
    size K moment cost budget hb hm hred x
  have hl : 1-eta ≤ 1-budget x := by linarith only [hx, he0]
  have hu : Real.exp (budget x) ≤ 1+eta :=
    (Real.exp_le_exp.mpr hx).trans (iteration_half_exp eta he0 he1)
  exact ⟨z,hz,fun y => ⟨
    (mul_le_mul_of_nonneg_right hl (hm x y)).trans (hM y).1,
    (hM y).2.trans (mul_le_mul_of_nonneg_right hu (hm x y))⟩,hC⟩

#print axioms iteration_half_exp
#print axioms iteration_finite_induction
#print axioms iteration_relative_induction

/-- Absorption of a positive weight into a form by its p-th root. -/
theorem iteration_absorb_root (p w x : ℝ) (hp : 0 < p) (hw : 0 ≤ w) :
    |w^(1/p)*x|^p = w*|x|^p := by
  rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hw _),
    Real.mul_rpow (Real.rpow_nonneg hw _) (abs_nonneg x),
    ← Real.rpow_mul hw, div_mul_cancel₀ _ hp.ne', Real.rpow_one]

#print axioms iteration_absorb_root

/-- Compose multipliers on the actual surviving labels, extend by zero,
and preserve the finite sums for every test (including signed costs). -/
theorem iteration_update_support {I : Type*} [Fintype I]
    (S : Finset I) (w : I → ℝ) (q : S → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hq : ∀ i, 0 ≤ q i)
    (hS : ∀ i ∉ S, w i = 0) :
    ∃ u : I → ℝ, (∀ i, 0 ≤ u i) ∧
      (univ.filter (fun i => u i ≠ 0)).card ≤
        (univ.filter (fun i : S => q i ≠ 0)).card ∧
      (∀ f : I → ℝ, (∑ i, u i*f i) = ∑ i : S, q i*(w i*f i)) ∧
      (∀ f : I → ℝ, (∑ i, w i*f i) = ∑ i : S, w i*f i) := by
  classical
  let u : I → ℝ := fun i => if hi : i ∈ S then w i*q ⟨i,hi⟩ else 0
  let Q : Finset S := univ.filter (fun i => q i ≠ 0)
  let emb : S ↪ I := ⟨Subtype.val, Subtype.val_injective⟩
  have hu0 (i : I) (hi : i ∉ S) : u i = 0 := by simp [u,hi]
  have huS (i : S) : u i = w i*q i := by simp [u,i.property]
  refine ⟨u,?_,?_,?_,?_⟩
  · intro i
    by_cases hi : i ∈ S
    · simpa only [u,dif_pos hi] using mul_nonneg (hw i) (hq ⟨i,hi⟩)
    · simp [hu0 i hi]
  · have hsub : univ.filter (fun i => u i ≠ 0) ⊆ Q.map emb := by
      intro i hi
      have hn := (mem_filter.mp hi).2
      have his : i ∈ S := by
        by_contra h
        exact hn (hu0 i h)
      have hnq : q ⟨i,his⟩ ≠ 0 := by
        intro hz
        exact hn (by simp [u,his,hz])
      exact mem_map.mpr ⟨⟨i,his⟩,mem_filter.mpr ⟨mem_univ _,hnq⟩,rfl⟩
    calc
      _ ≤ (Q.map emb).card := card_le_card hsub
      _ = Q.card := Finset.card_map emb
      _ = _ := rfl
  · intro f
    calc
      _ = ∑ i ∈ S, u i*f i := by
        symm
        apply sum_subset (subset_univ S)
        intro i _ hi
        rw [hu0 i hi,zero_mul]
      _ = ∑ i : S, u i*f i := (Finset.sum_coe_sort S (fun i => u i*f i)).symm
      _ = _ := by
        apply sum_congr rfl
        intro i _
        rw [huS i]
        ring
  · intro f
    calc
      _ = ∑ i ∈ S, w i*f i := by
        symm
        apply sum_subset (subset_univ S)
        intro i _ hi
        rw [hS i hi,zero_mul]
      _ = _ := (Finset.sum_coe_sort S (fun i => w i*f i)).symm

#print axioms iteration_update_support

end
end PTIterationScale

