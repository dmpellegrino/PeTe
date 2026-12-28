import FarmerJohnson.ZZZLatticeExtension
import Mathlib.Analysis.Normed.Lp.PiLp

/-! The block Hamming cube with its actual positive weighted metric. -/
noncomputable section
open scoped BigOperators ENNReal

namespace FarmerJohnson.WeightedBlock
open LatticeTransport LatticeExtension

variable {ι : Type*} [Fintype ι]
structure Cube (L : ℕ) (w : ι → ℝ) where
  val : BlockCube L ι

def equiv (L : ℕ) (w : ι → ℝ) : Cube L w ≃ BlockCube L ι where
  toFun := Cube.val
  invFun := Cube.mk
  left_inv u := by cases u; rfl
  right_inv _ := rfl

instance (L : ℕ) (w : ι → ℝ) : Fintype (Cube L w) :=
  by
  classical
  exact Fintype.ofEquiv (BlockCube L ι) (equiv L w).symm

variable (L : ℕ) (w : ι → ℝ) [Fact (∀ i, 0<w i)]

instance : MetricSpace (Cube L w) where
  dist u v := weightedDist L w u.val v.val
  dist_self u := weightedDist_self L w u.val
  dist_comm u v := weightedDist_comm L w u.val v.val
  dist_triangle u v z := weightedDist_triangle L w (fun i => (Fact.out (p := ∀ i, 0<w i) i).le) _ _ _
  eq_of_dist_eq_zero := by
    intro u v h
    apply (equiv L w).injective
    funext i j
    change u.val i j = v.val i j
    by_contra hne
    have hw : 0 < w i := Fact.out (p := ∀ i, 0<w i) i
    have hn (k : ι) : 0 ≤ w k * CubeInvariant.hammingDist (u.val k) (v.val k) := by
      apply mul_nonneg (Fact.out (p := ∀ i, 0<w i) k).le
      unfold CubeInvariant.hammingDist
      apply Finset.sum_nonneg
      intro a ha
      split_ifs <;> norm_num
    have hi : (1:ℝ) ≤ CubeInvariant.hammingDist (u.val i) (v.val i) := by
      unfold CubeInvariant.hammingDist
      have hh := Finset.single_le_sum (f := fun k : Fin L => if u.val i k = v.val i k then (0:ℝ) else 1)
        (fun k _ => by dsimp; split_ifs <;> norm_num) (Finset.mem_univ j)
      simpa [hne] using hh
    have hle := Finset.single_le_sum (f := fun k => w k*CubeInvariant.hammingDist (u.val k) (v.val k))
      (fun k _ => hn k) (Finset.mem_univ i)
    change (∑ k, w k*CubeInvariant.hammingDist (u.val k) (v.val k)) = 0 at h
    rw [h] at hle
    change w i * CubeInvariant.hammingDist (u.val i) (v.val i) ≤ 0 at hle
    nlinarith [mul_le_mul_of_nonneg_left hi hw.le]

theorem cube_dist (u v : Cube L w) : dist u v = weightedDist L w u.val v.val := rfl

theorem cube_diameter (u v : Cube L w) :
    dist u v ≤ ∑ k, w k * (L:ℝ) := by
  rw [cube_dist, weightedDist]
  apply Finset.sum_le_sum
  intro k hk
  apply mul_le_mul_of_nonneg_left _ (Fact.out (p := ∀ i, 0<w i) k).le
  unfold CubeInvariant.hammingDist
  calc
    _ ≤ ∑ _ : Fin L, (1:ℝ) := by
      apply Finset.sum_le_sum
      intro j hj
      split_ifs <;> norm_num
    _ = _ := by simp

/-- Actual ℓ₁ realization via flattening the weighted bit blocks. -/
def embedding (u : Cube L w) : PiLp 1 (fun _ : ι × Fin L => ℝ) :=
  (WithLp.equiv 1 _).symm (fun ij => if u.val ij.1 ij.2 then w ij.1 else 0)

theorem embedding_dist (u v : Cube L w) :
    dist (embedding L w u) (embedding L w v) = dist u v := by
  rw [PiLp.dist_eq_of_L1, Fintype.sum_prod_type, cube_dist, weightedDist]
  apply Finset.sum_congr rfl
  intro i hi
  unfold CubeInvariant.hammingDist
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  change |(if u.val i j then w i else 0)-(if v.val i j then w i else 0)| =
    w i * (if u.val i j = v.val i j then 0 else 1)
  have hw := (Fact.out (p := ∀ i, 0<w i) i).le
  cases u.val i j <;> cases v.val i j <;> simp [abs_of_nonneg hw]

theorem embedding_isometry : Isometry (embedding L w) :=
  isometry_iff_dist_eq.mpr (embedding_dist L w)

end FarmerJohnson.WeightedBlock

#print axioms FarmerJohnson.WeightedBlock.cube_dist
#print axioms FarmerJohnson.WeightedBlock.cube_diameter
#print axioms FarmerJohnson.WeightedBlock.embedding_isometry
