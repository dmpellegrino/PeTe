import FarmerJohnson.ZZZZZZGridCube
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Exact scalar test transfer along the block grid/cube retraction. -/
noncomputable section
open scoped BigOperators
namespace FarmerJohnson.GridCube

variable {ι : Type*}
abbrev Grid (m : ι → ℕ) := ∀ i, Fin (m i+1)

def encodeGrid (m : ι → ℕ) (x : Grid m) : BlockCube m :=
  encode m (fun i => (x i).val)

/-- The retraction takes values in the bounded integer grid itself. -/
def decodeGrid (m : ι → ℕ) (z : BlockCube m) : Grid m :=
  fun i => ⟨∑ j : Fin (m i), if z ⟨i,j⟩ then 1 else 0, by
    apply Nat.lt_succ_of_le
    calc
      _ ≤ ∑ _j : Fin (m i), (1:ℕ) := Finset.sum_le_sum fun j _ => by
        split <;> omega
      _ = _ := by simp⟩

def gridReal (m : ι → ℕ) (x : Grid m) : ι → ℝ := fun i => (x i).val

theorem gridReal_decodeGrid (m : ι → ℕ) (z : BlockCube m) :
    gridReal m (decodeGrid m z) = decode m z := by
  funext i
  unfold gridReal decodeGrid decode
  simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, bit]

@[simp] theorem decodeGrid_encodeGrid (m : ι → ℕ) (x : Grid m) :
    decodeGrid m (encodeGrid m x) = x := by
  have h := gridReal_decodeGrid m (encodeGrid m x)
  rw [encodeGrid, decode_encode m (fun i => (x i).val) (fun i => Nat.le_of_lt_succ (x i).isLt)] at h
  funext i
  apply Fin.ext
  have hi := congrFun h i
  change ((decodeGrid m (encodeGrid m x) i).val : ℝ)=(x i).val at hi
  exact_mod_cast hi

variable [Fintype ι]

theorem encodeGrid_isometry (m : ι → ℕ) (x y : Grid m) :
    CubeInvariant.hammingDist (encodeGrid m x) (encodeGrid m y) =
      gridDist (gridReal m x) (gridReal m y) :=
  encode_isometry m _ _ (fun i => Nat.le_of_lt_succ (x i).isLt)
    (fun i => Nat.le_of_lt_succ (y i).isLt)

theorem decodeGrid_contraction (m : ι → ℕ) (z w : BlockCube m) :
    gridDist (gridReal m (decodeGrid m z)) (gridReal m (decodeGrid m w)) ≤
      CubeInvariant.hammingDist z w := by
  rw [gridReal_decodeGrid, gridReal_decodeGrid]
  exact decode_contraction m z w

def GridScalarContract (m : ι → ℕ) (g : Grid m → ℝ) : Prop :=
  ∀ x y, |g x-g y| ≤ gridDist (gridReal m x) (gridReal m y)

def CubeScalarContract (m : ι → ℕ) (g : BlockCube m → ℝ) : Prop :=
  ∀ x y, |g x-g y| ≤ CubeInvariant.hammingDist x y

theorem scalar_restrict (m : ι → ℕ) (g : BlockCube m → ℝ)
    (hg : CubeScalarContract m g) : GridScalarContract m (g ∘ encodeGrid m) := by
  intro x y
  rw [← encodeGrid_isometry]
  exact hg _ _

theorem scalar_extend (m : ι → ℕ) (g : Grid m → ℝ)
    (hg : GridScalarContract m g) : CubeScalarContract m (g ∘ decodeGrid m) :=
  fun x y => (hg _ _).trans (decodeGrid_contraction m x y)

variable {J : Type*} [Fintype J]

/-- For every finite weighted list of pairs, the entire range of scalar
powered test sums is preserved by the block encoding. -/
theorem scalar_values_eq (m : ι → ℕ) (x y : J → Grid m) (w : J → ℝ) (p : ℝ) :
    Set.range (fun g : {g : BlockCube m → ℝ // CubeScalarContract m g} =>
      ∑ j, w j * Real.rpow |g.val (encodeGrid m (x j))-g.val (encodeGrid m (y j))| p) =
    Set.range (fun g : {g : Grid m → ℝ // GridScalarContract m g} =>
      ∑ j, w j * Real.rpow |g.val (x j)-g.val (y j)| p) := by
  ext v
  constructor
  · rintro ⟨g,rfl⟩
    exact ⟨⟨g.val ∘ encodeGrid m, scalar_restrict m g.val g.property⟩,rfl⟩
  · rintro ⟨g,rfl⟩
    refine ⟨⟨g.val ∘ decodeGrid m, scalar_extend m g.val g.property⟩,?_⟩
    simp only [Function.comp_apply, decodeGrid_encodeGrid]

theorem powered_denominator_eq (m : ι → ℕ) (x y : J → Grid m) (w : J → ℝ) (p : ℝ) :
    sSup (Set.range (fun g : {g : BlockCube m → ℝ // CubeScalarContract m g} =>
      ∑ j, w j * Real.rpow |g.val (encodeGrid m (x j))-g.val (encodeGrid m (y j))| p)) =
    sSup (Set.range (fun g : {g : Grid m → ℝ // GridScalarContract m g} =>
      ∑ j, w j * Real.rpow |g.val (x j)-g.val (y j)| p)) := by
  rw [scalar_values_eq]

end FarmerJohnson.GridCube
end

#print axioms FarmerJohnson.GridCube.gridReal_decodeGrid
#print axioms FarmerJohnson.GridCube.decodeGrid_encodeGrid
#print axioms FarmerJohnson.GridCube.encodeGrid_isometry
#print axioms FarmerJohnson.GridCube.decodeGrid_contraction
#print axioms FarmerJohnson.GridCube.scalar_restrict
#print axioms FarmerJohnson.GridCube.scalar_extend
#print axioms FarmerJohnson.GridCube.scalar_values_eq
#print axioms FarmerJohnson.GridCube.powered_denominator_eq
