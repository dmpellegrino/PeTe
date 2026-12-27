import RosPartition
import Mathlib.LinearAlgebra.Pi
open Finset RosFamily RosBridge
namespace RosAssembly
variable {m b d L : ℕ}
def restrictBlock (σ : Family m b d) (l : Fin d × Fin m) :
    (Fin m × Fin b → ℝ) →ₗ[ℝ] (Fin b → ℝ) where
  toFun x k := x (σ l.1 (l.2,k))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def assemble (σ : Family m b d) (J : (Fin b → ℝ) →ₗ[ℝ] (Fin L → ℝ)) :
    (Fin m × Fin b → ℝ) →ₗ[ℝ] ((Fin d × Fin m) × Fin L → ℝ) where
  toFun x u := J (restrictBlock σ u.1 x) u.2
  map_add' x y := by ext u; simp
  map_smul' c x := by ext u; simp

theorem power_bounds {p C : ℝ} (σ : Family m b d)
    (J : (Fin b → ℝ) →ₗ[ℝ] (Fin L → ℝ))
    (hJ : ∀ v, (∑ k, v k ^ 2)^(p/2) ≤ ∑ i, |J v i|^p ∧
      (∑ i, |J v i|^p) ≤ C * (∑ k, v k ^ 2)^(p/2))
    (x : Fin m × Fin b → ℝ) :
    let B := ∑ l, (∑ i ∈ blocks σ l, x i ^ 2)^(p/2)
    let T := ∑ u, |assemble σ J x u|^p
    B ≤ T ∧ T ≤ C*B := by
  have he (l : Fin d × Fin m) :
      ∑ i ∈ blocks σ l, x i ^ 2 = ∑ k, restrictBlock σ l x k ^ 2 := by
    rw [blocks, sum_image (block_inj σ l).injOn]
    rfl
  dsimp only
  rw [Fintype.sum_prod_type (f := fun u => |assemble σ J x u|^p), mul_sum]
  simp only [he]
  exact ⟨sum_le_sum fun l _ => (hJ (restrictBlock σ l x)).1,
    sum_le_sum fun l _ => (hJ (restrictBlock σ l x)).2⟩

theorem real_blocks {p C : ℝ} (hp : 2 < p) (hm : 0 < m) (hb : 0 < b) (hc : 0 ≤ C)
    (J : (Fin b → ℝ) →ₗ[ℝ] (Fin L → ℝ))
    (hJ : ∀ v, (∑ k, v k ^ 2)^(p/2) ≤ ∑ i, |J v i|^p ∧
      (∑ i, |J v i|^p) ≤ C * (∑ k, v k ^ 2)^(p/2)) :
    let d := ⌈(b:ℝ)^(p/2-1)⌉₊
    ∃ T : (Fin m × Fin b → ℝ) →ₗ[ℝ] ((Fin d × Fin m) × Fin L → ℝ),
    ∀ x, let U := (∑ i, |x i|^p) + (m:ℝ)^(1-p/2)*(∑ i, x i ^ 2)^(p/2)
         let V := (1/(d:ℝ)) * (∑ u, |T x u|^p)
         (1/2:ℝ) * U ≤ V ∧ V ≤ C * RosPartition.upperConstant (p/2) * U := by
  obtain ⟨σ,hσ⟩ := RosPartition.squared_blocks hp hm hb
  refine ⟨assemble σ J, ?_⟩
  intro x
  obtain ⟨h₁,h₂⟩ := power_bounds σ J hJ x
  obtain ⟨g₁,g₂⟩ := hσ x
  refine ⟨g₁.trans (mul_le_mul_of_nonneg_left h₁ (by positivity)), ?_⟩
  dsimp only
  apply le_trans (mul_le_mul_of_nonneg_left h₂ (by positivity))
  rw [mul_left_comm, mul_assoc C]
  exact mul_le_mul_of_nonneg_left g₂ hc
#print axioms real_blocks
end RosAssembly
