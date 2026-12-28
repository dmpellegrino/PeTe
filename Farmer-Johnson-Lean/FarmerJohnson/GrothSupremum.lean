import FarmerJohnson.GrothTrace
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic

/-! The finite-vector supremum in the elementary real Grothendieck proof.
The supremum runs over all finite Euclidean ranks and is bounded directly. -/
noncomputable section
open scoped BigOperators

namespace FarmerJohnson.GrothProof
open GrothTrace
variable {I J D : Type*} [Fintype I] [Fintype J] [Fintype D]

def dot (u v : D → ℝ) : ℝ := ∑ k, u k * v k

def sqNorm (u : D → ℝ) : ℝ := ∑ k, (u k)^2

def vectorBilinear (A : Matrix I J ℝ) (u : I → D → ℝ) (v : J → D → ℝ) : ℝ :=
  ∑ i, ∑ j, A i j * dot (u i) (v j)

theorem sqNorm_nonneg (u : D → ℝ) : 0≤sqNorm u :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem dot_abs_le_one (u v : D → ℝ) (hu : sqNorm u≤1) (hv : sqNorm v≤1) :
    |dot u v|≤1 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v
  change (dot u v)^2 ≤ sqNorm u*sqNorm v at h
  have he := mul_le_mul hu hv (sqNorm_nonneg _) (by norm_num : (0:ℝ)≤1)
  rw [one_mul] at he
  have hs : |dot u v|^2≤(1:ℝ)^2 := by
    rw [sq_abs,one_pow]
    exact h.trans he
  exact (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp hs

theorem vectorBilinear_entries (A : Matrix I J ℝ) (u : I → D → ℝ) (v : J → D → ℝ)
    (hu : ∀ i, sqNorm (u i)≤1) (hv : ∀ j, sqNorm (v j)≤1) :
    |vectorBilinear A u v| ≤ ∑ i, ∑ j, |A i j| := by
  unfold vectorBilinear
  calc
    _ ≤ ∑ i, |∑ j, A i j*dot (u i) (v j)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ∑ j, |A i j*dot (u i) (v j)| :=
      Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i hi
      apply Finset.sum_le_sum
      intro j hj
      rw [abs_mul]
      simpa using mul_le_mul_of_nonneg_left (dot_abs_le_one _ _ (hu i) (hv j)) (abs_nonneg (A i j))

/-- The supremum is taken over all finite-dimensional real Euclidean
unit-vector systems, not over a fixed rank. -/
def vectorValues (A : Matrix I J ℝ) : Set ℝ :=
  {r | ∃ n : ℕ, ∃ u : I → Fin n → ℝ, ∃ v : J → Fin n → ℝ,
    (∀ i, sqNorm (u i)≤1) ∧ (∀ j, sqNorm (v j)≤1) ∧ r=|vectorBilinear A u v|}

def vectorNorm (A : Matrix I J ℝ) : ℝ := sSup (vectorValues A)

theorem vectorValues_nonempty (A : Matrix I J ℝ) : (vectorValues A).Nonempty := by
  refine ⟨0,0,fun _ _ => 0,fun _ _ => 0,?_,?_,?_⟩
  · intro i; simp [sqNorm]
  · intro j; simp [sqNorm]
  · simp [vectorBilinear,dot]

theorem vectorValues_bdd (A : Matrix I J ℝ) : BddAbove (vectorValues A) := by
  refine ⟨∑ i, ∑ j, |A i j|,?_⟩
  rintro r ⟨n,u,v,hu,hv,rfl⟩
  exact vectorBilinear_entries A u v hu hv

theorem vectorNorm_fin_ge (A : Matrix I J ℝ) {n : ℕ}
    (u : I → Fin n → ℝ) (v : J → Fin n → ℝ)
    (hu : ∀ i, sqNorm (u i)≤1) (hv : ∀ j, sqNorm (v j)≤1) :
    |vectorBilinear A u v| ≤ vectorNorm A :=
  le_csSup (vectorValues_bdd A) ⟨n,u,v,hu,hv,rfl⟩

theorem vectorNorm_nonneg (A : Matrix I J ℝ) : 0≤vectorNorm A :=
  le_csSup (vectorValues_bdd A) (by
    have h : (0:ℝ)∈vectorValues A := by
      refine ⟨0,fun _ _ => 0,fun _ _ => 0,?_,?_,?_⟩ <;> simp [sqNorm,vectorBilinear,dot]
    exact h)

/-- The bound applies to vectors indexed by any finite type, in
particular to the finite sample space of the Rademacher law. -/
theorem vectorNorm_ge (A : Matrix I J ℝ) (u : I → D → ℝ) (v : J → D → ℝ)
    (hu : ∀ i, sqNorm (u i)≤1) (hv : ∀ j, sqNorm (v j)≤1) :
    |vectorBilinear A u v| ≤ vectorNorm A := by
  let e := (Fintype.equivFin D).symm
  let u' := fun i => u i ∘ e
  let v' := fun j => v j ∘ e
  have hu' (i : I) : sqNorm (u' i)≤1 := by
    change (∑ k, (u i (e k))^2)≤1
    rw [Equiv.sum_comp e (fun k => (u i k)^2)]
    exact hu i
  have hv' (j : J) : sqNorm (v' j)≤1 := by
    change (∑ k, (v j (e k))^2)≤1
    rw [Equiv.sum_comp e (fun k => (v j k)^2)]
    exact hv j
  have he : vectorBilinear A u' v' = vectorBilinear A u v := by
    unfold vectorBilinear
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    congr 1
    unfold dot u' v'
    exact Equiv.sum_comp e (fun k => u i k*v j k)
  rw [← he]
  exact vectorNorm_fin_ge A u' v' hu' hv'

theorem sqNorm_scale (c : ℝ) (u : D → ℝ) :
    sqNorm (fun k => c*u k) = c^2*sqNorm u := by
  unfold sqNorm
  rw [Finset.mul_sum]
  simp only [mul_pow]

theorem vectorBilinear_scale_left (A : Matrix I J ℝ) (c : ℝ)
    (u : I → D → ℝ) (v : J → D → ℝ) :
    vectorBilinear A (fun i k => c*u i k) v = c*vectorBilinear A u v := by
  unfold vectorBilinear dot
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro k hk
  ring

theorem vectorBilinear_scale_right (A : Matrix I J ℝ) (c : ℝ)
    (u : I → D → ℝ) (v : J → D → ℝ) :
    vectorBilinear A u (fun j k => c*v j k) = c*vectorBilinear A u v := by
  unfold vectorBilinear dot
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro k hk
  ring

theorem small_left (A : Matrix I J ℝ) (u : I → D → ℝ) (v : J → D → ℝ)
    (hu : ∀ i, sqNorm (u i)≤1/16) (hv : ∀ j, sqNorm (v j)≤1) :
    |vectorBilinear A u v| ≤ vectorNorm A/4 := by
  have H := vectorNorm_ge A (fun i k => 4*u i k) v (fun i => by
    rw [sqNorm_scale]
    nlinarith [hu i]) hv
  rw [vectorBilinear_scale_left,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤4)] at H
  linarith

theorem small_right (A : Matrix I J ℝ) (u : I → D → ℝ) (v : J → D → ℝ)
    (hu : ∀ i, sqNorm (u i)≤1) (hv : ∀ j, sqNorm (v j)≤1/16) :
    |vectorBilinear A u v| ≤ vectorNorm A/4 := by
  have H := vectorNorm_ge A u (fun j k => 4*v j k) hu (fun j => by
    rw [sqNorm_scale]
    nlinarith [hv j])
  rw [vectorBilinear_scale_right,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤4)] at H
  linarith

theorem vectorBilinear_add_left (A : Matrix I J ℝ)
    (u e : I → D → ℝ) (v : J → D → ℝ) :
    vectorBilinear A (fun i k => u i k+e i k) v =
      vectorBilinear A u v+vectorBilinear A e v := by
  unfold vectorBilinear dot
  simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro k hk
  ring

theorem vectorBilinear_add_right (A : Matrix I J ℝ)
    (u : I → D → ℝ) (v e : J → D → ℝ) :
    vectorBilinear A u (fun j k => v j k+e j k) =
      vectorBilinear A u v+vectorBilinear A u e := by
  unfold vectorBilinear dot
  simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro k hk
  ring

theorem vectorBilinear_scalarSum (A : Matrix I J ℝ) (u : I → D → ℝ) (v : J → D → ℝ) :
    vectorBilinear A u v = ∑ k, matrixBilinear A (fun i => u i k) (fun j => v j k) := by
  unfold vectorBilinear dot matrixBilinear
  simp_rw [Finset.mul_sum, ← mul_assoc]
  calc
    _ = ∑ i, ∑ k, ∑ j, A i j * u i k * v j k := by
      apply Finset.sum_congr rfl
      intro i hi
      exact Finset.sum_comm
    _ = _ := Finset.sum_comm

/-- If every unit-rank system satisfies the one-step rounding estimate,
the global supremum absorbs its two error contributions exactly. -/
theorem absorb (A : Matrix I J ℝ)
    (H : ∀ n : ℕ, ∀ u : I → Fin n → ℝ, ∀ v : J → Fin n → ℝ,
      (∀ i, sqNorm (u i)≤1) → (∀ j, sqNorm (v j)≤1) →
        |vectorBilinear A u v|≤64*signBilinearNorm A+vectorNorm A/2) :
    vectorNorm A ≤ 128*signBilinearNorm A := by
  have h : vectorNorm A ≤ 64*signBilinearNorm A+vectorNorm A/2 := by
    apply csSup_le (vectorValues_nonempty A)
    rintro r ⟨n,u,v,hu,hv,rfl⟩
    exact H n u v hu hv
  linarith

end FarmerJohnson.GrothProof

#print axioms FarmerJohnson.GrothProof.dot_abs_le_one
#print axioms FarmerJohnson.GrothProof.vectorValues_bdd
#print axioms FarmerJohnson.GrothProof.vectorNorm_ge
#print axioms FarmerJohnson.GrothProof.small_left
#print axioms FarmerJohnson.GrothProof.small_right
#print axioms FarmerJohnson.GrothProof.vectorBilinear_scalarSum
#print axioms FarmerJohnson.GrothProof.absorb
