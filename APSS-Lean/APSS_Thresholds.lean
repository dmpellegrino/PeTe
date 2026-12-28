module
public import Mathlib.Data.NNReal.Defs
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Push

public section
open scoped BigOperators NNReal
namespace APSS

/-- Coordinate maxima of a finite family of nonnegative weights. -/
def weightMax {X : Type*} {m : ℕ} (w : X → Fin m → ℝ≥0)
    (s : Finset X) (i : Fin m) : ℝ :=
  (s.sup (fun x => w x i) : ℝ≥0)

theorem weightMax_nonneg {X : Type*} {m : ℕ} (w : X → Fin m → ℝ≥0)
    (s : Finset X) (i : Fin m) : 0 ≤ weightMax w s i :=
  NNReal.zero_le_coe

theorem weightMax_insert {X : Type*} [DecidableEq X] {m : ℕ}
    (w : X → Fin m → ℝ≥0) (s : Finset X) (x : X) (i : Fin m) :
    weightMax w (insert x s) i = max (w x i : ℝ) (weightMax w s i) := by
  unfold weightMax
  rw [Finset.sup_insert]
  exact NNReal.coe_max _ _

theorem weightMax_mem {X : Type*} {m : ℕ}
    (w : X → Fin m → ℝ≥0) (s : Finset X) {x : X} (hx : x ∈ s) (i : Fin m) :
    (w x i : ℝ) ≤ weightMax w s i := by
  exact_mod_cast (Finset.le_sup (f := fun x => w x i) hx)

theorem weightMax_increment {X : Type*} [DecidableEq X] {m : ℕ}
    (w : X → Fin m → ℝ≥0) (s : Finset X) (x : X) :
    (∑ i, weightMax w (insert x s) i) =
      (∑ i, weightMax w s i) + ∑ i, max ((w x i : ℝ) - weightMax w s i) 0 := by
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [weightMax_insert]
  by_cases h : (w x i : ℝ) ≤ weightMax w s i
  · rw [max_eq_right h, max_eq_right (sub_nonpos.mpr h), add_zero]
  · have h' := le_of_not_ge h
    rw [max_eq_left h', max_eq_left (sub_nonneg.mpr h')]
    ring

/-- The greedy step in V68, Lemma thresholds. If every family of size k has
mass bounded by B k, and B N < N ε, the process must stop before N steps.
This conclusion is deterministic and applies to any family of weights. -/
theorem greedy_thresholds {X : Type*} {m : ℕ}
    (w : X → Fin m → ℝ≥0) (B : ℕ → ℝ) (ε : ℝ) (hε : 0 < ε)
    (N : ℕ) (hN : B N < (N : ℝ)*ε)
    (hmono : Monotone B)
    (hB : ∀ s : Finset X, (∑ i, weightMax w s i) ≤ B s.card) :
    ∃ t : Fin m → ℝ, (∀ i, 0 ≤ t i) ∧ (∑ i, t i) ≤ B N ∧
      ∀ x : X, (∑ i, max ((w x i : ℝ)-t i) 0) ≤ ε := by
  classical
  by_contra h
  push_neg at h
  have hg : ∀ k ≤ N, ∃ s : Finset X, s.card = k ∧
      (k : ℝ)*ε ≤ ∑ i, weightMax w s i := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨∅, rfl, by simp [weightMax]⟩
    | succ k ih =>
      intro hk
      obtain ⟨s, hs, hs'⟩ := ih (Nat.le_of_succ_le hk)
      have hmass : (∑ i, weightMax w s i) ≤ B N :=
        (hB s).trans (hmono (by rw [hs]; omega))
      obtain ⟨x,hx⟩ := h (weightMax w s) (weightMax_nonneg w s) hmass
      have hxs : x ∉ s := by
        intro hxmem
        have hz : (∑ i, max ((w x i : ℝ)-weightMax w s i) 0) = 0 := by
          apply Finset.sum_eq_zero
          intro i _
          exact max_eq_right (sub_nonpos.mpr (weightMax_mem w s hxmem i))
        rw [hz] at hx
        linarith
      refine ⟨insert x s, by rw [Finset.card_insert_of_notMem hxs, hs], ?_⟩
      rw [weightMax_increment, Nat.cast_succ]
      linarith
  obtain ⟨s,hs,hm⟩ := hg N le_rfl
  have hu := hB s
  rw [hs] at hu
  linarith

/-- A stopping index depending only on C, alpha and epsilon. -/
theorem sublinear_stopping_index (C α ε : ℝ) (hC : 0 ≤ C)
    (hα : 0 ≤ α) (hα1 : α < 1) (hε : 0 < ε) :
    ∃ N : ℕ, 0 < N ∧ C*(N : ℝ)^α < (N : ℝ)*ε := by
  obtain ⟨N,hN⟩ := exists_nat_gt (max 1 ((C/ε)^(1-α)⁻¹))
  have hNp : 0 < (N : ℝ) := lt_trans zero_lt_one ((le_max_left _ _).trans_lt hN)
  refine ⟨N, by exact_mod_cast hNp, ?_⟩
  have hβ : 0 < 1-α := sub_pos.mpr hα1
  have hbase : 0 ≤ C/ε := div_nonneg hC hε.le
  have hpow := Real.rpow_lt_rpow (Real.rpow_nonneg hbase _)
    ((le_max_right _ _).trans_lt hN) hβ
  rw [Real.rpow_inv_rpow hbase hβ.ne'] at hpow
  rw [Real.rpow_sub hNp, Real.rpow_one] at hpow
  have hNα : 0 < (N : ℝ)^α := Real.rpow_pos_of_pos hNp _
  have h1 := (div_lt_div_iff₀ hε hNα).mp hpow
  simpa only [mul_comm ε] using h1

/-- Uniform threshold mass from the sublinear coordinate-maxima estimate. -/
theorem sublinear_thresholds {X : Type*} {m : ℕ}
    (w : X → Fin m → ℝ≥0) (C α ε : ℝ)
    (hC : 0 ≤ C) (hα : 0 ≤ α) (hα1 : α < 1) (hε : 0 < ε)
    (hB : ∀ s : Finset X, (∑ i, weightMax w s i) ≤ C*(s.card : ℝ)^α) :
    ∃ N : ℕ, 0 < N ∧ C*(N : ℝ)^α < (N : ℝ)*ε ∧
      ∃ t : Fin m → ℝ, (∀ i, 0 ≤ t i) ∧ (∑ i, t i) ≤ C*(N : ℝ)^α ∧
        ∀ x : X, (∑ i, max ((w x i : ℝ)-t i) 0) ≤ ε := by
  obtain ⟨N,hN,hstop⟩ := sublinear_stopping_index C α ε hC hα hα1 hε
  refine ⟨N,hN,hstop,greedy_thresholds w (fun k => C*(k : ℝ)^α) ε hε N hstop ?_ hB⟩
  intro k l hkl
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hkl) hα) hC

#print axioms weightMax_nonneg
#print axioms weightMax_insert
#print axioms weightMax_mem
#print axioms weightMax_increment
#print axioms greedy_thresholds
#print axioms sublinear_stopping_index
#print axioms sublinear_thresholds
end APSS
