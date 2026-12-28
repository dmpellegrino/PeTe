import FarmerJohnson.K33Definitions

/-! Finite weighted tests for K_{3,3}. Arbitrary repeated ordered pairs
are aggregated without loss into the 6×6 matrix of nonnegative weights. -/

open scoped BigOperators
namespace FarmerJohnson.K33

noncomputable section

/-- A finite collection of weighted ordered pairs, including repetitions,
induces a matrix by summing the weights of all occurrences of each pair. -/
def matrixWeights {ι : Type*} [Fintype ι] (u v : ι → Fin 6)
    (weights : ι → ℝ) (i j : Fin 6) : ℝ :=
  ∑ l, if u l = i then (if v l = j then weights l else 0) else 0

/-- Aggregation preserves nonnegativity. -/
theorem matrixWeights_nonneg {ι : Type*} [Fintype ι] (u v : ι → Fin 6)
    (weights : ι → ℝ) (hw : ∀ l, 0 ≤ weights l) (i j : Fin 6) :
    0 ≤ matrixWeights u v weights i j := by
  unfold matrixWeights
  apply Finset.sum_nonneg
  intro l _
  by_cases hu : u l = i <;> by_cases hv : v l = j <;> simp [hu, hv, hw l]

/-- The regrouping is valid for every real-valued function of the ordered
pair (in particular for metric and scalar difference powers). -/
theorem matrixWeights_sum_eq {ι : Type*} [Fintype ι] (u v : ι → Fin 6)
    (weights : ι → ℝ) (f : Fin 6 → Fin 6 → ℝ) :
    (∑ i : Fin 6, ∑ j : Fin 6, matrixWeights u v weights i j * f i j) =
      ∑ l, weights l * f (u l) (v l) := by
  unfold matrixWeights
  calc
    _ = ∑ i : Fin 6, ∑ l, ∑ j : Fin 6,
        (if u l = i then (if v l = j then weights l else 0) else 0) * f i j := by
      apply Finset.sum_congr rfl
      intro i _
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
    _ = ∑ l, ∑ i : Fin 6, ∑ j : Fin 6,
        (if u l = i then (if v l = j then weights l else 0) else 0) * f i j := by
      rw [Finset.sum_comm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro l _
      calc
        _ = ∑ i : Fin 6, if i = u l then weights l * f i (v l) else 0 := by
          apply Finset.sum_congr rfl
          intro i _
          by_cases hi : i = u l
          · subst i
            simp [eq_comm]
          · have hi' : u l ≠ i := Ne.symm hi
            simp [hi, hi']
        _ = _ := by simp

/-- Conversely, any matrix is the list of all 36 ordered pairs, with its
entry as the weight. This is an exact inverse to aggregation. -/
theorem matrixWeights_prod_eq (w : Fin 6 → Fin 6 → ℝ) :
    matrixWeights (fun l : Fin 6 × Fin 6 => l.1) (fun l => l.2)
      (fun l => w l.1 l.2) = w := by
  funext i j
  unfold matrixWeights
  rw [Fintype.sum_prod_type]
  simp [eq_comm]

/-- Aggregation is invariant under reindexing by a finite equivalence. -/
theorem matrixWeights_reindex {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : κ ≃ ι) (u v : ι → Fin 6) (weights : ι → ℝ) :
    matrixWeights (fun j => u (e j)) (fun j => v (e j)) (fun j => weights (e j)) =
      matrixWeights u v weights := by
  funext i j
  unfold matrixWeights
  exact e.sum_comp (fun l => if u l = i then (if v l = j then weights l else 0) else 0)

/-- Every matrix is represented by a Fin-indexed list of ordered pairs. -/
theorem exists_list_matrix (w : Fin 6 → Fin 6 → ℝ) (hw : ∀ i j, 0 ≤ w i j) :
    ∃ (k : ℕ) (u v : Fin k → Fin 6) (weights : Fin k → ℝ),
      (∀ l, 0 ≤ weights l) ∧ matrixWeights u v weights = w := by
  let e := (Fintype.equivFin (Fin 6 × Fin 6)).symm
  refine ⟨Fintype.card (Fin 6 × Fin 6), fun l => (e l).1, fun l => (e l).2,
    fun l => w (e l).1 (e l).2, fun l => hw _ _, ?_⟩
  rw [matrixWeights_reindex e (fun l : Fin 6 × Fin 6 => l.1) (fun l => l.2)
    (fun l => w l.1 l.2), matrixWeights_prod_eq]

/-- Powered numerator of an ordinary finite weighted test. -/
def listNumerator {ι : Type*} [Fintype ι] (u v : ι → Fin 6)
    (weights : ι → ℝ) (p : ℝ) : ℝ :=
  ∑ l, weights l * Real.rpow (graphDist (u l) (v l) : ℝ) p

/-- Powered scalar sum of the same weighted test. -/
def listScalarSum {ι : Type*} [Fintype ι] (u v : ι → Fin 6)
    (weights : ι → ℝ) (p : ℝ) (g : Fin 6 → ℝ) : ℝ :=
  ∑ l, weights l * Real.rpow |g (u l) - g (v l)| p

/-- Actual powered scalar supremum for an arbitrary finite list. -/
def listDenominator {ι : Type*} [Fintype ι] (u v : ι → Fin 6)
    (weights : ι → ℝ) (p : ℝ) : ℝ :=
  sSup (Set.range (fun g : {g : Fin 6 → ℝ // ScalarContraction g} =>
    listScalarSum u v weights p g.val))

theorem matrixWeights_numerator {ι : Type*} [Fintype ι] (u v : ι → Fin 6)
    (weights : ι → ℝ) (p : ℝ) :
    numerator (matrixWeights u v weights) p = listNumerator u v weights p :=
  matrixWeights_sum_eq u v weights (fun i j => Real.rpow (graphDist i j : ℝ) p)

theorem matrixWeights_scalarSum {ι : Type*} [Fintype ι] (u v : ι → Fin 6)
    (weights : ι → ℝ) (p : ℝ) (g : Fin 6 → ℝ) :
    scalarSum (matrixWeights u v weights) p g = listScalarSum u v weights p g :=
  matrixWeights_sum_eq u v weights (fun i j => Real.rpow |g i - g j| p)

theorem matrixWeights_denominator {ι : Type*} [Fintype ι] (u v : ι → Fin 6)
    (weights : ι → ℝ) (p : ℝ) :
    denominator (matrixWeights u v weights) p = listDenominator u v weights p := by
  unfold denominator scalarValues listDenominator
  simp only [matrixWeights_scalarSum]

/-- Powered admissibility over all nonnegative weight matrices. -/
def MatrixPoweredAdmissible (p C : ℝ) : Prop :=
  ∀ w : Fin 6 → Fin 6 → ℝ, (∀ i j, 0 ≤ w i j) → numerator w p ≤ C * denominator w p

/-- Powered admissibility over all finite weighted lists of pairs. -/
def ListPoweredAdmissible (p C : ℝ) : Prop :=
  ∀ (k : ℕ) (u v : Fin k → Fin 6) (weights : Fin k → ℝ),
    (∀ l, 0 ≤ weights l) → listNumerator u v weights p ≤ C * listDenominator u v weights p

theorem poweredAdmissible_iff (p C : ℝ) :
    MatrixPoweredAdmissible p C ↔ ListPoweredAdmissible p C := by
  constructor
  · intro h k u v weights hw
    simpa only [matrixWeights_numerator, matrixWeights_denominator] using
      h (matrixWeights u v weights) (matrixWeights_nonneg u v weights hw)
  · intro h w hw
    obtain ⟨k, u, v, weights, hw', hmat⟩ := exists_list_matrix w hw
    have H := h k u v weights hw'
    rw [← matrixWeights_numerator, ← matrixWeights_denominator, hmat] at H
    exact H

/-- Unpowered admissibility uses nonnegative p-th roots of the sums. -/
def MatrixAdmissible (p C : ℝ) : Prop :=
  ∀ w : Fin 6 → Fin 6 → ℝ, (∀ i j, 0 ≤ w i j) →
    Real.rpow (numerator w p) (1/p) ≤ C * Real.rpow (denominator w p) (1/p)

/-- Ordinary admissibility for the finite weighted list formulation. -/
def ListAdmissible (p C : ℝ) : Prop :=
  ∀ (k : ℕ) (u v : Fin k → Fin 6) (weights : Fin k → ℝ),
    (∀ l, 0 ≤ weights l) →
      Real.rpow (listNumerator u v weights p) (1/p) ≤
        C * Real.rpow (listDenominator u v weights p) (1/p)

theorem admissible_iff (p C : ℝ) : MatrixAdmissible p C ↔ ListAdmissible p C := by
  constructor
  · intro h k u v weights hw
    simpa only [matrixWeights_numerator, matrixWeights_denominator] using
      h (matrixWeights u v weights) (matrixWeights_nonneg u v weights hw)
  · intro h w hw
    obtain ⟨k, u, v, weights, hw', hmat⟩ := exists_list_matrix w hw
    have H := h k u v weights hw'
    rw [← matrixWeights_numerator, ← matrixWeights_denominator, hmat] at H
    exact H

end
end FarmerJohnson.K33

#print axioms FarmerJohnson.K33.matrixWeights_nonneg
#print axioms FarmerJohnson.K33.matrixWeights_sum_eq
#print axioms FarmerJohnson.K33.matrixWeights_prod_eq

#print axioms FarmerJohnson.K33.matrixWeights_reindex
#print axioms FarmerJohnson.K33.exists_list_matrix
#print axioms FarmerJohnson.K33.matrixWeights_numerator
#print axioms FarmerJohnson.K33.matrixWeights_scalarSum
#print axioms FarmerJohnson.K33.matrixWeights_denominator
#print axioms FarmerJohnson.K33.poweredAdmissible_iff
#print axioms FarmerJohnson.K33.admissible_iff
