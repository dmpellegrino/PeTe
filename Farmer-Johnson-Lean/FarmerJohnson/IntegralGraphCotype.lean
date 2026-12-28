import FarmerJohnson.IntegralCotypeEmbedding
import FarmerJohnson.FiniteL1Cotype
open scoped BigOperators
namespace FarmerJohnson.IntegralBlock
open Rademacher
noncomputable section
variable {S : Type*} [Fintype S] {d n : ℕ}

def graphL1Vector (v : S → Fin d → ℝ) (u : S → ℝ) :
    S ⊕ (Fin d → Bool) → ℝ :=
  Sum.elim u (fun r => signedSum (fun i => ∑ s, u s * v s i) r)

def graphL1Weights (δ : ℝ) : S ⊕ (Fin d → Bool) → ℝ :=
  Sum.elim (fun _ => δ/2) (fun _ => ((2:ℝ)^d)⁻¹)

theorem graphL1Vector_norm (v : S → Fin d → ℝ) (δ : ℝ) (u : S → ℝ) :
    weightedL1 (graphL1Weights δ) (graphL1Vector v u) = l1EmbeddingNorm v δ u := by
  unfold weightedL1 graphL1Weights graphL1Vector l1EmbeddingNorm cubeAverage
  rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, Finset.mul_sum]

theorem graphL1Vector_signed (v : S → Fin d → ℝ)
    (u : Fin n → S → ℝ) (r : Fin n → Bool) (j : S ⊕ (Fin d → Bool)) :
    graphL1Vector v (fun s => signedSum (fun i => u i s) r) j =
    signedSum (fun i => graphL1Vector v (u i) j) r := by
  cases j with
  | inl s => rfl
  | inr t =>
    simp only [graphL1Vector, Sum.elim_inr, signedSum]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    calc
      (∑ j : Fin d, ∑ s : S, ∑ i : Fin n,
          sign (t j) * (sign (r i) * u i s * v s j)) =
        ∑ j : Fin d, ∑ i : Fin n, ∑ s : S,
          sign (t j) * (sign (r i) * u i s * v s j) := by
          apply Finset.sum_congr rfl
          intro j hj
          rw [Finset.sum_comm]
      _ = ∑ i : Fin n, ∑ j : Fin d, ∑ s : S,
           sign (t j) * (sign (r i) * u i s * v s j) := Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i hi
        apply Finset.sum_congr rfl
        intro j hj
        apply Finset.sum_congr rfl
        intro s hs
        ring

theorem graph_cotype_first (v : S → Fin d → ℝ) (δ : ℝ) (hδ : 0 ≤ δ)
    (u : Fin n → S → ℝ) :
    Real.sqrt (∑ i, ‖graphVector v δ (u i)‖^2) ≤
      6 * (((2:ℝ)^n)⁻¹ *
        ∑ r : Fin n → Bool, ‖graphVector v δ (fun s => signedSum (fun i => u i s) r)‖) := by
  let A (i : Fin n) := ‖graphVector v δ (u i)‖
  let B (i : Fin n) := l1EmbeddingNorm v δ (u i)
  let t (r : Fin n → Bool) := fun s => signedSum (fun i => u i s) r
  let c : ℝ := ((2:ℝ)^n)⁻¹
  have hc : 0 ≤ c := by unfold c; positivity
  have hs : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have hAB (i : Fin n) : A i ≤ Real.sqrt 3 * B i := by
    have h := (graph_l1_distortion v δ hδ (u i)).1
    simpa only [mul_comm] using (div_le_iff₀ hs).mp h
  have hAB2 : Real.sqrt (∑ i, A i ^ 2) ≤ Real.sqrt 3 * Real.sqrt (∑ i, B i ^ 2) := by
    have hh : (∑ i, A i ^ 2) ≤ (Real.sqrt 3)^2 * (∑ i, B i^2) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i hi
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (hAB i) _
    exact (Real.sqrt_le_sqrt hh).trans_eq (by rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hs.le])
  have hw (j : S ⊕ (Fin d → Bool)) : 0 ≤ graphL1Weights δ j := by
    cases j <;> simp [graphL1Weights]; positivity
  have hC := weightedL1_cotype (graphL1Weights δ) hw (fun i => graphL1Vector v (u i))
  simp_rw [graphL1Vector_norm] at hC
  have hCS : Real.sqrt (∑ i, B i^2) ≤ Real.sqrt 3 * (c * ∑ r, l1EmbeddingNorm v δ (t r)) := by
    change Real.sqrt (∑ i, B i^2) ≤ _
    convert hC using 1
    congr 2
    apply Finset.sum_congr rfl
    intro r hr
    rw [← graphL1Vector_norm]
    congr 1
    funext j
    exact graphL1Vector_signed v u r j
  have hsum : (∑ r, l1EmbeddingNorm v δ (t r)) ≤ ∑ r, 2 * ‖graphVector v δ (t r)‖ :=
    Finset.sum_le_sum (fun r _ => (graph_l1_distortion v δ hδ (t r)).2)
  calc
    _ = Real.sqrt (∑ i, A i^2) := rfl
    _ ≤ Real.sqrt 3 * Real.sqrt (∑ i, B i^2) := hAB2
    _ ≤ Real.sqrt 3 * (Real.sqrt 3 * (c * ∑ r, l1EmbeddingNorm v δ (t r))) :=
      mul_le_mul_of_nonneg_left hCS hs.le
    _ ≤ Real.sqrt 3 * (Real.sqrt 3 * (c * ∑ r, 2 * ‖graphVector v δ (t r)‖)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum hc) hs.le) hs.le
    _ = _ := by
      rw [← Finset.mul_sum, ← mul_assoc (Real.sqrt 3), Real.mul_self_sqrt (by norm_num : 0 ≤ (3:ℝ))]
      ring
end
end FarmerJohnson.IntegralBlock
#print axioms FarmerJohnson.IntegralBlock.graphL1Vector_norm
#print axioms FarmerJohnson.IntegralBlock.graphL1Vector_signed
#print axioms FarmerJohnson.IntegralBlock.graph_cotype_first
