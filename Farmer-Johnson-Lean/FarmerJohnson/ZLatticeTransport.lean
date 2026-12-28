import FarmerJohnson.LatticeCycle
import FarmerJohnson.LatticeCosets

/-! Actual weighted Hamming costs of the one-coordinate coset matchings. -/
noncomputable section
open scoped BigOperators

namespace FarmerJohnson.LatticeTransport
open LatticeCycle LatticeCosets

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι]
variable (L : ℕ) [NeZero (2*L)]

abbrev Torus (L : ℕ) (ι : Type*) := ι → ZMod (2*L)
abbrev BlockCube (L : ℕ) (ι : Type*) := ι → Fin L → Bool

def torusEmbed (u : Torus L ι) : BlockCube L ι :=
  fun k => embed L (u k)

def weightedDist (w : ι → ℝ) (u v : BlockCube L ι) : ℝ :=
  ∑ k, w k * CubeInvariant.hammingDist (u k) (v k)

omit [DecidableEq ι] in
theorem weightedDist_embed (w : ι → ℝ) (u v : Torus L ι) :
    weightedDist L w (torusEmbed L u) (torusEmbed L v) =
      ∑ k, w k * cycleNorm L (v k-u k) := by
  unfold weightedDist torusEmbed
  simp only [embed_isometry]

omit [NeZero (2*L)] in
theorem cycleNorm_zero : cycleNorm L 0 = 0 := by
  unfold cycleNorm
  simp

theorem columnMatching_distance (columns : ι → κ → ZMod (2*L))
    (w : ι → ℝ) (x y : κ → ZMod (2*L)) (k : ι) (a : ZMod (2*L))
    (ha : (fun j => a*columns k j) = y-x) (hs : a=1 ∨ a= -1)
    (u : Fiber columns x) :
    weightedDist L w (torusEmbed L u.val)
        (torusEmbed L (columnMatching columns x y k a ha u).val) = w k := by
  rw [weightedDist_embed]
  have hpt (i : ι) :
      w i * cycleNorm L ((columnMatching columns x y k a ha u).val i-u.val i)
        = if i=k then w i else 0 := by
    rw [columnMatching_apply]
    have hh : u.val i + (if i=k then a else 0) - u.val i = (if i=k then a else 0) := by abel
    rw [hh]
    by_cases hi : i=k
    · rcases hs with h|h
      · simp [hi, h, cycleNorm_one]
      · simp [hi, h, cycleNorm_neg, cycleNorm_one]
    · simp [hi, cycleNorm_zero]
  simp only [hpt]
  simp

end FarmerJohnson.LatticeTransport

#print axioms FarmerJohnson.LatticeTransport.weightedDist_embed
#print axioms FarmerJohnson.LatticeTransport.columnMatching_distance
