import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Finite expander tail counting. The only combinatorial input is the
one-step closed-neighborhood cardinal growth for small sets. -/
open Set
namespace FarmerJohnson.CK
noncomputable section

variable {V : Type*} [Fintype V]

/-- Closed one-step graph neighborhood of a finite vertex set. -/
def closedNbrs (adj : V → V → Prop) (A : Finset V) : Finset V := by
  classical
  exact Finset.univ.filter (fun v => v ∈ A ∨ ∃ w ∈ A, adj v w)

/-- Strict upper tail at level a+kδ. -/
def upperTail (g : V → ℝ) (a δ : ℝ) (k : ℕ) : Finset V :=
  Finset.univ.filter (fun v => a+(k:ℝ)*δ < g v)

/-- Strict absolute tail at level kδ. -/
def absTail (g : V → ℝ) (a δ : ℝ) (k : ℕ) : Finset V :=
  Finset.univ.filter (fun v => (k:ℝ)*δ < |g v-a|)

theorem mem_closedNbrs (adj : V → V → Prop) (A : Finset V) (v : V) :
    v ∈ closedNbrs adj A ↔ v ∈ A ∨ ∃ w ∈ A, adj v w := by
  classical
  simp [closedNbrs]

theorem mem_upperTail (g : V → ℝ) (a δ : ℝ) (k : ℕ) (v : V) :
    v ∈ upperTail g a δ k ↔ a+(k:ℝ)*δ < g v := by simp [upperTail]

theorem mem_absTail (g : V → ℝ) (a δ : ℝ) (k : ℕ) (v : V) :
    v ∈ absTail g a δ k ↔ (k:ℝ)*δ < |g v-a| := by simp [absTail]

theorem upperTail_subset_zero (g : V → ℝ) (a δ : ℝ) (hδ : 0 ≤ δ) (k : ℕ) :
    upperTail g a δ k ⊆ upperTail g a δ 0 := by
  intro v hv
  rw [mem_upperTail] at hv ⊢
  have h : 0 ≤ (k:ℝ)*δ := by positivity
  push_cast
  linarith

/-- Every closed neighbor of the (k+1)-tail lies in the k-tail. -/
theorem closedNbrs_upperTail_succ (adj : V → V → Prop) (g : V → ℝ)
    (a δ : ℝ) (hδ : 0 ≤ δ) (hg : ∀ v w, adj v w → |g v-g w| ≤ δ) (k : ℕ) :
    closedNbrs adj (upperTail g a δ (k+1)) ⊆ upperTail g a δ k := by
  intro v hv
  rw [mem_closedNbrs] at hv
  rw [mem_upperTail]
  rcases hv with hv | ⟨w,hw,hvw⟩
  · rw [mem_upperTail] at hv
    push_cast at hv
    linarith
  · rw [mem_upperTail] at hw
    push_cast at hw
    have h := (abs_le.mp (hg v w hvw)).1
    linarith

/-- Upper-tail cardinal decay by (at least) one geometric factor per step. -/
theorem upperTail_geom (adj : V → V → Prop) (g : V → ℝ)
    (a δ q : ℝ) (hδ : 0 ≤ δ) (hq : 0 < q)
    (hg : ∀ v w, adj v w → |g v-g w| ≤ δ)
    (hexp : ∀ A : Finset V, 2*A.card ≤ Fintype.card V →
      q*(A.card:ℝ) ≤ ((closedNbrs adj A).card:ℝ))
    (hmed : 2*(upperTail g a δ 0).card ≤ Fintype.card V) (k : ℕ) :
    q^k*((upperTail g a δ k).card:ℝ) ≤ (Fintype.card V:ℝ)/2 := by
  have hhalf (k : ℕ) : 2*(upperTail g a δ k).card ≤ Fintype.card V :=
    (Nat.mul_le_mul_left 2 (Finset.card_le_card (upperTail_subset_zero g a δ hδ k))).trans hmed
  induction k with
  | zero =>
      have h : (2:ℝ)*((upperTail g a δ 0).card:ℝ) ≤ (Fintype.card V:ℝ) := by exact_mod_cast hmed
      simp only [pow_zero,one_mul]
      linarith
  | succ k ih =>
      have hstep : q*((upperTail g a δ (k+1)).card:ℝ) ≤ ((upperTail g a δ k).card:ℝ) :=
        (hexp _ (hhalf (k+1))).trans (by
          exact_mod_cast Finset.card_le_card (closedNbrs_upperTail_succ adj g a δ hδ hg k))
      calc
        q^(k+1)*((upperTail g a δ (k+1)).card:ℝ)
            = q^k*(q*((upperTail g a δ (k+1)).card:ℝ)) := by rw [pow_succ,mul_assoc]
        _ ≤ q^k*((upperTail g a δ k).card:ℝ) := mul_le_mul_of_nonneg_left hstep (pow_nonneg hq.le _)
        _ ≤ _ := ih

/-- The median upper and lower bounds combine into the absolute tail. -/
theorem absTail_geom (adj : V → V → Prop) (g : V → ℝ)
    (a δ q : ℝ) (hδ : 0 ≤ δ) (hq : 0 < q)
    (hg : ∀ v w, adj v w → |g v-g w| ≤ δ)
    (hexp : ∀ A : Finset V, 2*A.card ≤ Fintype.card V →
      q*(A.card:ℝ) ≤ ((closedNbrs adj A).card:ℝ))
    (hmedPlus : 2*(upperTail g a δ 0).card ≤ Fintype.card V)
    (hmedMinus : 2*(upperTail (fun v => -g v) (-a) δ 0).card ≤ Fintype.card V)
    (k : ℕ) :
    q^k*((absTail g a δ k).card:ℝ) ≤ (Fintype.card V:ℝ) := by
  classical
  have hneg : ∀ v w, adj v w → |(-g v)-(-g w)| ≤ δ := by
    intro v w h
    rw [show -g v - -g w = -(g v-g w) by linarith,abs_neg]
    exact hg v w h
  have hp := upperTail_geom adj g a δ q hδ hq hg hexp hmedPlus k
  have hm := upperTail_geom adj (fun v => -g v) (-a) δ q hδ hq hneg hexp hmedMinus k
  have hsub : absTail g a δ k ⊆ upperTail g a δ k ∪ upperTail (fun v => -g v) (-a) δ k := by
    intro v hv
    rw [mem_absTail] at hv
    rw [Finset.mem_union,mem_upperTail,mem_upperTail]
    by_cases h : 0 ≤ g v-a
    · left
      rw [abs_of_nonneg h] at hv
      linarith
    · right
      rw [abs_of_nonpos (le_of_not_ge h)] at hv
      linarith
  have hc : ((absTail g a δ k).card:ℝ) ≤ ((upperTail g a δ k).card:ℝ) +
      ((upperTail (fun v => -g v) (-a) δ k).card:ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  calc
    q^k*((absTail g a δ k).card:ℝ)
        ≤ q^k*(((upperTail g a δ k).card:ℝ) +
          ((upperTail (fun v => -g v) (-a) δ k).card:ℝ)) :=
      mul_le_mul_of_nonneg_left hc (pow_nonneg hq.le _)
    _ ≤ _ := by rw [mul_add]; linarith

/-- The normalized tail probability is at most q^{-k}. -/
theorem absTail_probability [Nonempty V] (adj : V → V → Prop) (g : V → ℝ)
    (a δ q : ℝ) (hδ : 0 ≤ δ) (hq : 0 < q)
    (hg : ∀ v w, adj v w → |g v-g w| ≤ δ)
    (hexp : ∀ A : Finset V, 2*A.card ≤ Fintype.card V →
      q*(A.card:ℝ) ≤ ((closedNbrs adj A).card:ℝ))
    (hmedPlus : 2*(upperTail g a δ 0).card ≤ Fintype.card V)
    (hmedMinus : 2*(upperTail (fun v => -g v) (-a) δ 0).card ≤ Fintype.card V)
    (k : ℕ) :
    ((absTail g a δ k).card:ℝ)/(Fintype.card V:ℝ) ≤ (q^k)⁻¹ := by
  have hN : (0:ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have hqk : 0 < q^k := pow_pos hq _
  have h := absTail_geom adj g a δ q hδ hq hg hexp hmedPlus hmedMinus k
  apply (div_le_iff₀ hN).mpr
  apply (le_inv_mul_iff₀ hqk).mpr
  exact h

end
end FarmerJohnson.CK
#print axioms FarmerJohnson.CK.closedNbrs_upperTail_succ
#print axioms FarmerJohnson.CK.upperTail_geom
#print axioms FarmerJohnson.CK.absTail_geom
#print axioms FarmerJohnson.CK.absTail_probability
