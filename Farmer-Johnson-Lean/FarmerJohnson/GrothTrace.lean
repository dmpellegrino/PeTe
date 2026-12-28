import FarmerJohnson.GrothMatrixNorm

/-! Exact finite trace algebra in the nonintegrality construction.
The only non-elementary analytic input, the real Grothendieck
inequality, is expressed explicitly as a hypothesis on a constant,
never as a new axiom. -/
open scoped BigOperators
namespace FarmerJohnson.GrothTrace
noncomputable section
variable {I J : Type*} [Fintype I] [Fintype J]
variable {d : ℕ}

abbrev SignCube (d : ℕ) := Fin d → Bool

def signMatrix (d : ℕ) : Matrix (SignCube d) (Fin d) ℝ :=
  fun r k => signBit (r k)

def columnMatrix (u : I → Fin d → ℝ) : Matrix (Fin d) I ℝ :=
  fun k i => u i k

def rowMatrix (v : J → Fin d → ℝ) : Matrix J (Fin d) ℝ :=
  fun j k => v j k

def euclideanPair (u v : Fin d → ℝ) : ℝ := ∑ k, u k * v k

def euclideanSq (u : Fin d → ℝ) : ℝ := ∑ k, (u k)^2

/-- The exact trace expansion for arbitrary real column and row
vectors, in particular for Q and the Rademacher sign embedding R. -/
theorem trace_column_matrix_row (A : Matrix I J ℝ) (u : I → Fin d → ℝ)
    (v : J → Fin d → ℝ) :
    Matrix.trace (columnMatrix u * A * rowMatrix v) =
      ∑ i, ∑ j, A i j * euclideanPair (u i) (v j) := by
  rw [Matrix.trace_mul_cycle (columnMatrix u) A (rowMatrix v),
    Matrix.trace_mul_comm (rowMatrix v * columnMatrix u) A]
  unfold Matrix.trace
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.diag_apply,Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [Matrix.mul_apply]
  congr 1
  unfold euclideanPair
  apply Finset.sum_congr rfl
  intro k _
  simp [rowMatrix,columnMatrix,mul_comm]

theorem trace_sign_embedding (A : Matrix I (SignCube d) ℝ) (u : I → Fin d → ℝ) :
    Matrix.trace (columnMatrix u * A * signMatrix d) =
      ∑ i, ∑ r, A i r * euclideanPair (u i) (fun k => signBit (r k)) :=
  trace_column_matrix_row A u _

theorem euclideanSq_sign (r : SignCube d) :
    euclideanSq (fun k => signBit (r k)) = (d:ℝ) := by
  have hs (k : Fin d) : signBit (r k)^2 = 1 := by
    rw [← sq_abs,signBit_abs]
    norm_num
  simp [euclideanSq,hs]

theorem euclideanSq_normalized_sign (hd : 0 < d) (r : SignCube d) :
    euclideanSq (fun k => signBit (r k)/Real.sqrt d) = 1 := by
  have hdR : (0:ℝ) < d := by exact_mod_cast hd
  have hs : Real.sqrt (d:ℝ) ≠ 0 := (Real.sqrt_pos.2 hdR).ne'
  unfold euclideanSq
  simp_rw [div_pow,← Finset.sum_div]
  change euclideanSq (fun k => signBit (r k))/(Real.sqrt d)^2 = 1
  rw [euclideanSq_sign,Real.sq_sqrt hdR.le,div_self hdR.ne']

/-- The real finite Grothendieck inequality at the indicated index
types and Euclidean rank. This is a mathematical hypothesis for the
following reduction, not a proved theorem or an axiom. -/
def FiniteGrothendieckBound (K : ℝ) (I J : Type*) [Fintype I] [Fintype J] (d : ℕ) : Prop :=
  ∀ (A : Matrix I J ℝ) (u : I → Fin d → ℝ) (v : J → Fin d → ℝ),
    (∀ i, euclideanSq (u i) ≤ 1) → (∀ j, euclideanSq (v j) ≤ 1) →
    |∑ i, ∑ j, A i j * euclideanPair (u i) (v j)| ≤ K*signBilinearNorm A

/-- The exact trace bound in the manuscript from an explicit finite
real Grothendieck inequality premise. -/
theorem groth_trace_bound (K : ℝ) (hK : FiniteGrothendieckBound K I (SignCube d) d)
    (hd : 0 < d) (A : Matrix I (SignCube d) ℝ) (u : I → Fin d → ℝ)
    (hu : ∀ i, euclideanSq (u i) ≤ 1) :
    |Matrix.trace (columnMatrix u * A * signMatrix d)| ≤
      K * Real.sqrt d * ‖matrixOperator A‖ := by
  let v : SignCube d → Fin d → ℝ := fun r k => signBit (r k)/Real.sqrt d
  have hv : ∀ r, euclideanSq (v r) ≤ 1 := fun r => (euclideanSq_normalized_sign hd r).le
  have h := hK A u v hu hv
  have hs : 0 < Real.sqrt (d:ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hd)
  have hp (i : I) (r : SignCube d) :
      euclideanPair (u i) (fun k => signBit (r k)) =
        Real.sqrt d * euclideanPair (u i) (v r) := by
    unfold euclideanPair
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    dsimp [v]
    field_simp [hs.ne']
  rw [trace_sign_embedding]
  simp_rw [hp, ← mul_assoc]
  have he : ∑ i, ∑ j, A i j * (Real.sqrt d * euclideanPair (u i) (v j)) =
      Real.sqrt d * ∑ i, ∑ j, A i j * euclideanPair (u i) (v j) := by
    simp_rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  -- Pull out √d (its sign is positive), and apply the real inequality.
  calc
    |∑ i, ∑ r, A i r * Real.sqrt d * euclideanPair (u i) (v r)| =
        Real.sqrt d * |∑ i, ∑ r, A i r * euclideanPair (u i) (v r)| := by
      simp_rw [mul_assoc]
      rw [he,abs_mul,abs_of_pos hs]
    _ ≤ Real.sqrt d * (K*signBilinearNorm A) := mul_le_mul_of_nonneg_left h hs.le
    _ = _ := by rw [← matrixOperator_norm_eq_signNorm]; ring

theorem groth_trace_bound_derivative (K L δ : ℝ)
    (hK0 : 0 ≤ K) (hK : FiniteGrothendieckBound K I (SignCube d) d)
    (hd : 0 < d)
    (A : Matrix I (SignCube d) ℝ) (u : I → Fin d → ℝ)
    (hu : ∀ i, euclideanSq (u i) ≤ 1) (hA : ‖matrixOperator A‖ ≤ 2*L/δ) :
    |Matrix.trace (columnMatrix u * A * signMatrix d)| ≤ 2*K*L*Real.sqrt d/δ := by
  have H := groth_trace_bound K hK hd A u hu
  calc
    _ ≤ K*Real.sqrt d*‖matrixOperator A‖ := H
    _ ≤ K*Real.sqrt d*(2*L/δ) :=
      mul_le_mul_of_nonneg_left hA (mul_nonneg hK0 (Real.sqrt_nonneg _))
    _ = _ := by ring

end
end FarmerJohnson.GrothTrace
#print axioms FarmerJohnson.GrothTrace.trace_column_matrix_row
#print axioms FarmerJohnson.GrothTrace.trace_sign_embedding
#print axioms FarmerJohnson.GrothTrace.euclideanSq_sign
#print axioms FarmerJohnson.GrothTrace.euclideanSq_normalized_sign
#print axioms FarmerJohnson.GrothTrace.groth_trace_bound
#print axioms FarmerJohnson.GrothTrace.groth_trace_bound_derivative
