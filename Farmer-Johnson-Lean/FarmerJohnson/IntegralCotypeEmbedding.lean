import FarmerJohnson.IntegralGraphTarget
import FarmerJohnson.RademacherCube

open scoped BigOperators
namespace FarmerJohnson.IntegralBlock
noncomputable section
variable {S : Type*} [Fintype S] {d : ℕ}

/-- The exact L1 norm of the coefficient and sign components of the
embedding in the paper; the second component has uniform probability. -/
def l1EmbeddingNorm (v : S → Fin d → ℝ) (δ : ℝ) (u : S → ℝ) : ℝ :=
  (δ/2)*∑ s, |u s| +
    Rademacher.cubeAverage (fun i => ∑ s, u s * v s i) abs

theorem graph_l1_distortion (v : S → Fin d → ℝ) (δ : ℝ) (hδ : 0 ≤ δ)
    (u : S → ℝ) :
    ‖graphVector v δ u‖ / Real.sqrt 3 ≤ l1EmbeddingNorm v δ u ∧
    l1EmbeddingNorm v δ u ≤ 2 * ‖graphVector v δ u‖ := by
  let A : ℝ := (δ/2)*∑ s, |u s|
  let B : ℝ := Real.sqrt (∑ i, (∑ s, u s * v s i)^2)
  let C : ℝ := Rademacher.cubeAverage (fun i => ∑ s, u s * v s i) abs
  have hA : 0 ≤ A := by unfold A; positivity
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  have hC : B / Real.sqrt 3 ≤ C := Rademacher.cube_first_lower _
  have hC' : C ≤ B := Rademacher.cube_first_upper _
  have hc0 : 0 ≤ C := (by positivity : 0 ≤ B / Real.sqrt 3).trans hC
  have hs : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have hs1 : 1 ≤ Real.sqrt 3 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by norm_num)
  rw [graphVector_norm v δ hδ]
  change max A B / Real.sqrt 3 ≤ A + C ∧ A + C ≤ 2 * max A B
  constructor
  · rw [div_le_iff₀ hs, max_le_iff]
    constructor
    · have hh := mul_le_mul_of_nonneg_left hs1 hA
      nlinarith [mul_nonneg hc0 hs.le]
    · have hh := (div_le_iff₀ hs).mp hC
      nlinarith [mul_nonneg hA hs.le]
  · linarith [le_max_left A B, le_max_right A B]

end
end FarmerJohnson.IntegralBlock

#print axioms FarmerJohnson.IntegralBlock.graph_l1_distortion
