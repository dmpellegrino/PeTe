import APSS_RankedFarLowerEnergy

open MeasureTheory ProbabilityTheory GaussianMeasure
open scoped BigOperators NNReal
namespace APSS
noncomputable section
set_option maxHeartbeats 1500000

/-- Every finite family of dyadic levels has a positive finite level bound. -/
theorem rankedFar_levels_bounded {m n : ℕ} (a : Fin m → ℕ) (b : Fin n → ℕ) :
    ∃ M : ℕ, 0 < M ∧ (∀ i, a i < M) ∧ (∀ j, b j < M) := by
  refine ⟨1+(∑ i, a i)+(∑ j, b j),by omega,?_,?_⟩
  · intro i
    have H : a i ≤ ∑ i, a i := Finset.single_le_sum (fun j _ => Nat.zero_le (a j)) (Finset.mem_univ i)
    omega
  · intro j
    have H : b j ≤ ∑ j, b j := Finset.single_le_sum (fun i _ => Nat.zero_le (b i)) (Finset.mem_univ j)
    omega

/-- From positive weights of total mass at most one, obtain the common finite
index space of dyadic levels in the near and far block arguments. -/
theorem rankedFar_levels_exist {n : ℕ} (ν : Fin n → ℝ)
    (hν : ∀ j, 0 < ν j) (hMass : ∑ j, ν j ≤ 1) :
    ∃ N : ℕ, 0 < N ∧ ∃ level : Fin n → Fin N,
      ∀ j, (2:ℝ)^(level j).val ≤ weakLogWeight (ν j) ∧
        weakLogWeight (ν j) < 2*(2:ℝ)^(level j).val := by
  have h1 (j : Fin n) : ν j ≤ 1 :=
    (Finset.single_le_sum (fun i _ => (hν i).le) (Finset.mem_univ j)).trans hMass
  have H (j : Fin n) := (weakDyadic_level (weakLogWeight_ge_one (hν j) (h1 j))).exists
  choose l hl using H
  obtain ⟨N,hN,_,hb⟩ := rankedFar_levels_bounded (fun _ : Fin 0 => 0) l
  exact ⟨N,hN,fun j => ⟨l j,hb j⟩,hl⟩

/-- The disjoint row-band levels exist for the upper far matrix. Rows below
weight 16 do not belong to its support. -/
theorem rankedFar_row_levels_exist {m : ℕ} (r : Fin m → ℝ) :
    ∃ row : Fin m → ℕ, ∀ i, 16 ≤ r i →
      16*(2:ℝ)^(row i) ≤ r i ∧ r i < 32*(2:ℝ)^(row i) := by
  have H (i : Fin m) := (weakDyadic_level (show 1 ≤ max 1 (r i/16) from le_max_left _ _)).exists
  choose row hrow using H
  refine ⟨row,?_⟩
  intro i hi
  have hi' : 1 ≤ r i/16 := by linarith
  have Hi := hrow i
  rw [max_eq_right hi'] at Hi
  constructor <;> linarith

/-- Cumulative sets of columns have precisely the dimensions needed by the
upper far rectangular lemma, directly from the weight mass bound. -/
theorem rankedFar_upper_card {n : ℕ} (ν : Fin n → ℝ) (col : Fin n → ℕ)
    (hν : ∀ j, 0 < ν j) (hMass : ∑ j, ν j ≤ 1)
    (hc : ∀ j, weakLogWeight (ν j) < 2*(2:ℝ)^(col j)) (k : ℕ) :
    ((Finset.univ.filter (fun j : Fin n => col j ≤ k)).card:ℝ) ≤ Real.exp (2*(2:ℝ)^k) := by
  have HS : Finset.univ.filter (fun j : Fin n => col j ≤ k) ⊆
      Finset.univ.filter (fun j => weakLogWeight (ν j) < 2*(2:ℝ)^k) := by
    intro j hj
    have hj' := (Finset.mem_filter.mp hj).2
    have H : (2:ℝ)^(col j) ≤ (2:ℝ)^k := pow_le_pow_right₀ (by norm_num) hj'
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(hc j).trans_le (by linarith)⟩
  have HH := Finset.card_le_card HS
  exact (by exact_mod_cast HH : ((Finset.univ.filter (fun j : Fin n => col j ≤ k)).card:ℝ) ≤
      ((Finset.univ.filter (fun j => weakLogWeight (ν j) < 2*(2:ℝ)^k)).card:ℝ)).trans
    (weakLogWeight_sublevel_card ν hν hMass _)

/-- All hypotheses of the two far rectangular lemmas now follow from the
positive weights and the normalized column mass. No block cardinality or
energy estimate is assumed. -/
theorem rankedFar_complete {m n : ℕ} (hd : 0 < m*n)
    (A : Fin m → Fin n → ℝ) (μ : Fin m → ℝ) (ν : Fin n → ℝ) (col : Fin n → ℕ)
    {p q v t : ℝ} (hpt : p.HolderConjugate t) (hpq : p ≤ q) (hq2 : q < 2)
    (hqv : q.HolderConjugate v)
    (hμ : ∀ i, 0 < μ i) (hν : ∀ j, 0 < ν j)
    (hμmass : ∑ i, μ i ≤ 1) (hνmass : ∑ j, ν j ≤ 1)
    (hμineq : ∀ i j, (1/2:ℝ)*|A i j|^q*ν j ≤ μ i)
    (hνineq : ∀ i j, (1/2:ℝ)*|A i j|^t*μ i ≤ ν j)
    (hcol : ∀ j, (∑ i, |A i j|^q) ≤ 1)
    (hlevel : ∀ j, (2:ℝ)^(col j) ≤ weakLogWeight (ν j) ∧
      weakLogWeight (ν j) < 2*(2:ℝ)^(col j)) :
    let r := fun i => weakLogWeight (μ i)
    (∫ z, matrixOperator p q (gaussianMatrix (rankedBlock_lowerPart A r col t) z) ∂stdGaussianE (m*n)) ≤
      2*gaussianMomentFactor t*gridSquareFunctionSup v t (fun j i => A i j)+72 ∧
    (∫ z, matrixOperator p q (gaussianMatrix (rankedBlock_upperPart A r col) z) ∂stdGaussianE (m*n)) ≤
      2*gaussianMomentFactor q*gridSquareFunctionSup p q A+72 := by
  intro r
  let c := fun j => weakLogWeight (ν j)
  have hμ1 (i : Fin m) : μ i ≤ 1 :=
    (Finset.single_le_sum (fun j _ => (hμ j).le) (Finset.mem_univ i)).trans hμmass
  have hr (i : Fin m) : 1 ≤ r i := weakLogWeight_ge_one (hμ i) (hμ1 i)
  have hw (i : Fin m) (j : Fin n) :
      |A i j|^q ≤ 2*Real.exp (c j-r i) ∧ |A i j|^t ≤ 2*Real.exp (r i-c j) :=
    weakLogWeight_blocks (hμ i) (hν j) (hμineq i j) (hνineq i j)
  obtain ⟨row,hrow⟩ := rankedFar_row_levels_exist r
  obtain ⟨M,_,hrowM,hcolM⟩ := rankedFar_levels_bounded row col
  constructor
  · apply rankedFar_lower_bound (M := M) hd A r col hpt hqv hr hcolM
    · intro k _
      exact weakLogWeight_sublevel_card μ hμ hμmass _
    · intro k _ x hx y
      exact rankedFar_lower_energy A r c col hpt hpq hq2 hqv hcol
        (fun j => (hlevel j).1) (fun i j => (hw i j).2) k x hx y
  · apply rankedFar_upper_bound (M := M) hd A r col row hpt.lt.le hqv.lt.le
    · intro i hi
      exact ⟨hrowM i,hrow i hi⟩
    · intro k _
      exact rankedFar_upper_card ν col hν hνmass (fun j => (hlevel j).2) k
    · intro k _ x hx y
      exact rankedFar_upper_energy A r c col row hpt.lt hpq hq2 hqv hcol
        (fun j => (hlevel j).2) hrow (fun i j => (hw i j).1) k x hx y

/-- The normalized square-function hypothesis used by Theorem B directly
gives the column q-mass condition, without a separate assumption. -/
theorem rankedFar_column_mass {m n : ℕ} (A : Fin m → Fin n → ℝ)
    {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (hD : gridSquareFunctionSup p q A ≤ 1) :
    ∀ j, (∑ i, |A i j|^q) ≤ 1 := by
  intro j
  have H := gridSquareFunctionSup_column_power A hp hq j
  have H' := Real.rpow_le_rpow (gridSquareFunctionSup_nonneg A hp hq) hD hq.le
  rw [Real.one_rpow] at H'
  exact H.trans H'

#print axioms rankedFar_levels_bounded
#print axioms rankedFar_levels_exist
#print axioms rankedFar_row_levels_exist
#print axioms rankedFar_upper_card
#print axioms rankedFar_complete
#print axioms rankedFar_column_mass
end
end APSS
