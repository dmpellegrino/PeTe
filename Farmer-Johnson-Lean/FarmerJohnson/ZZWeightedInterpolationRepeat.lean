import FarmerJohnson.WeightedInterpolation
import FarmerJohnson.ZZZZZZGridCube
import Mathlib.Algebra.Order.Floor.Ring

/-! Clipping gives the global weighted Manhattan extension. Repeated
bits and the arithmetic mean give the reduction to ordinary cubes. -/
noncomputable section
open scoped BigOperators
namespace FarmerJohnson.WeightedInterpolation

def clip (x : ℝ) : ℝ := min 1 (max 0 x)

theorem clip_bounds (x : ℝ) : 0 ≤ clip x ∧ clip x ≤ 1 :=
  ⟨le_min (by norm_num) (le_max_left _ _),min_le_left _ _⟩

theorem clip_of_bounds (x : ℝ) (h₀ : 0 ≤ x) (h₁ : x ≤ 1) : clip x=x := by
  simp [clip,max_eq_right h₀,min_eq_right h₁]

theorem max_const_abs_sub_le (a x y : ℝ) : |max a x-max a y| ≤ |x-y| := by
  have h1 := max_sub_max_le_max a x a y
  have h2 := max_sub_max_le_max a y a x
  rw [sub_self] at h1 h2
  have h := abs_nonneg (x-y)
  have hx := le_abs_self (x-y)
  have hy := neg_le_abs (x-y)
  apply abs_le.mpr
  constructor
  · have h2' := h2.trans (max_le h (show y-x ≤ |x-y| by linarith))
    linarith
  · exact h1.trans (max_le h hx)

theorem min_const_abs_sub_le (a x y : ℝ) : |min a x-min a y| ≤ |x-y| := by
  have h := max_const_abs_sub_le (-a) (-x) (-y)
  rw [max_neg_neg,max_neg_neg,neg_sub_neg,neg_sub_neg,abs_sub_comm (min a y),abs_sub_comm y x] at h
  exact h

theorem clip_contraction (x y : ℝ) : |clip x-clip y| ≤ |x-y| :=
  (min_const_abs_sub_le 1 (max 0 x) (max 0 y)).trans (max_const_abs_sub_le 0 x y)

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

def globalExtension (n : ℕ) (A : Vertices n → H) (t : Box n) : H :=
  interpolant n A (fun i => clip (t i))

theorem globalExtension_vertex (n : ℕ) (A : Vertices n → H) (v : Vertices n) :
    globalExtension n A (fun i => vertexCoord (v i))=A v := by
  unfold globalExtension
  have h : (fun i => clip (vertexCoord (v i))) = fun i => vertexCoord (v i) := by
    funext i
    apply clip_of_bounds <;> cases v i <;> norm_num [vertexCoord]
  rw [h]
  exact interpolant_vertex n A v

theorem globalExtension_weighted_bound (n : ℕ) (w : Fin n → ℝ) (A : Vertices n → H)
    (hw : ∀ i, 0 ≤ w i) (hA : edgeBound w A) (t s : Box n) :
    ‖globalExtension n A t-globalExtension n A s‖ ≤ ∑ i, w i*|t i-s i| := by
  unfold globalExtension
  apply (interpolant_weighted_bound n w A _ _ (fun i => clip_bounds _) (fun i => clip_bounds _) hA).trans
  exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (clip_contraction _ _) (hw i))

theorem globalExtension_mem_convexHull (n : ℕ) (A : Vertices n → H) (t : Box n) :
    globalExtension n A t ∈ convexHull ℝ (Set.range A) :=
  interpolant_mem_convexHull _ _ _ (fun _ => clip_bounds _)

variable {n : ℕ}

def repeatedVertex (k : Fin n → ℕ) (v : Vertices n) : GridCube.BlockCube k :=
  fun ij => v ij.1

def blockMean (k : Fin n → ℕ) (z : GridCube.BlockCube k) : Box n :=
  fun i => GridCube.decode k z i / k i

theorem blockMean_inBox (k : Fin n → ℕ) (hk : ∀ i, 0 < k i) (z : GridCube.BlockCube k) :
    inUnitBox (blockMean k z) := by
  intro i
  have hki : (0:ℝ)<k i := by exact_mod_cast hk i
  have h0 : 0 ≤ GridCube.decode k z i := by
    unfold GridCube.decode
    exact Finset.sum_nonneg fun j _ => by cases z ⟨i,j⟩ <;> norm_num [GridCube.bit]
  have h1 : GridCube.decode k z i ≤ k i := by
    unfold GridCube.decode
    calc
      _ ≤ ∑ _j : Fin (k i), (1:ℝ) := Finset.sum_le_sum fun j _ => by
        cases z ⟨i,j⟩ <;> norm_num [GridCube.bit]
      _ = _ := by simp
  exact ⟨div_nonneg h0 hki.le,(div_le_iff₀ hki).mpr (by simpa using h1)⟩

theorem blockMean_repeatedVertex (k : Fin n → ℕ) (hk : ∀ i, 0 < k i) (v : Vertices n) :
    blockMean k (repeatedVertex k v) = fun i => vertexCoord (v i) := by
  funext i
  have hki : (k i:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (hk i))
  unfold blockMean GridCube.decode repeatedVertex
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  cases v i
  · simp [GridCube.bit,vertexCoord]
  · simp [GridCube.bit,vertexCoord,hki]

/-- Repeated vertices induce the Hamming metric with the block lengths as weights. -/
theorem repeatedVertex_distance (k : Fin n → ℕ) (v u : Vertices n) :
    CubeInvariant.hammingDist (repeatedVertex k v) (repeatedVertex k u) =
      ∑ i, if v i=u i then 0 else (k i:ℝ) := by
  unfold CubeInvariant.hammingDist
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases h : v i = u i <;> simp [repeatedVertex,h]

def repeatedMap (k : Fin n → ℕ) (A : Vertices n → H) (z : GridCube.BlockCube k) : H :=
  interpolant n A (blockMean k z)

theorem repeatedMap_vertex (k : Fin n → ℕ) (hk : ∀ i, 0 < k i) (A : Vertices n → H)
    (v : Vertices n) : repeatedMap k A (repeatedVertex k v) = A v := by
  unfold repeatedMap
  rw [blockMean_repeatedVertex k hk]
  exact interpolant_vertex _ _ _

/-- The repeated-bit extension has constant at most τ on the ordinary cube
as soon as each block length is at least the weight divided by τ. -/
theorem repeatedMap_contraction (k : Fin n → ℕ) (hk : ∀ i, 0 < k i)
    (w : Fin n → ℝ) (τ : ℝ) (hτ : 0 ≤ τ) (hkw : ∀ i, w i ≤ τ*k i)
    (A : Vertices n → H) (hA : edgeBound w A) (z v : GridCube.BlockCube k) :
    ‖repeatedMap k A z-repeatedMap k A v‖ ≤ τ*CubeInvariant.hammingDist z v := by
  unfold repeatedMap
  apply (interpolant_weighted_bound n w A _ _ (blockMean_inBox k hk z)
    (blockMean_inBox k hk v) hA).trans
  have hterm (i : Fin n) : w i*|blockMean k z i-blockMean k v i| ≤
      τ*|GridCube.decode k z i-GridCube.decode k v i| := by
    have hki : (0:ℝ) < k i := by exact_mod_cast hk i
    unfold blockMean
    rw [← sub_div, abs_div, abs_of_nonneg hki.le]
    calc
      _ = (w i/(k i:ℝ))*|GridCube.decode k z i-GridCube.decode k v i| := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right ((div_le_iff₀ hki).mpr (hkw i)) (abs_nonneg _)
  calc
    _ ≤ ∑ i, τ*|GridCube.decode k z i-GridCube.decode k v i| := Finset.sum_le_sum fun i _ => hterm i
    _ = τ*GridCube.gridDist (GridCube.decode k z) (GridCube.decode k v) := by
      unfold GridCube.gridDist
      rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (GridCube.decode_contraction k z v) hτ

/-- After normalization, the entire repeated-bit cube is an ordinary contraction. -/
theorem normalized_repeatedMap_contraction (k : Fin n → ℕ) (hk : ∀ i, 0 < k i)
    (w : Fin n → ℝ) (τ : ℝ) (hτ : 0 < τ) (hkw : ∀ i, w i ≤ τ*k i)
    (A : Vertices n → H) (hA : edgeBound w A) (z v : GridCube.BlockCube k) :
    ‖τ⁻¹ • repeatedMap k A z-τ⁻¹ • repeatedMap k A v‖ ≤ CubeInvariant.hammingDist z v := by
  rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hτ.le)]
  calc
    _ ≤ τ⁻¹*(τ*CubeInvariant.hammingDist z v) :=
      mul_le_mul_of_nonneg_left (repeatedMap_contraction k hk w τ hτ.le hkw A hA z v)
        (inv_nonneg.mpr hτ.le)
    _ = _ := by rw [← mul_assoc,inv_mul_cancel₀ hτ.ne',one_mul]

/-- The lengths used in the paper: the new weights exceed the original
weights by strictly less than one mesh size. -/
def meshLength (w τ : ℝ) : ℕ := ⌈w/τ⌉₊

theorem meshLength_pos (w τ : ℝ) (hw : 0 < w) (hτ : 0 < τ) : 0 < meshLength w τ :=
  Nat.ceil_pos.mpr (div_pos hw hτ)

theorem meshLength_bounds (w τ : ℝ) (hw : 0 < w) (hτ : 0 < τ) :
    w ≤ τ*meshLength w τ ∧ τ*meshLength w τ < w+τ := by
  have hl := Nat.le_ceil (w/τ)
  have hu := Nat.ceil_lt_add_one (div_nonneg hw.le hτ.le)
  have heq : w/τ*τ=w := div_mul_cancel₀ _ hτ.ne'
  unfold meshLength
  constructor
  · have h := mul_le_mul_of_nonneg_right hl hτ.le
    rw [heq] at h
    linarith
  · have h := mul_lt_mul_of_pos_right hu hτ
    rw [add_mul,heq,one_mul] at h
    linarith

end FarmerJohnson.WeightedInterpolation
end

#print axioms FarmerJohnson.WeightedInterpolation.clip_contraction
#print axioms FarmerJohnson.WeightedInterpolation.globalExtension_vertex
#print axioms FarmerJohnson.WeightedInterpolation.globalExtension_weighted_bound
#print axioms FarmerJohnson.WeightedInterpolation.globalExtension_mem_convexHull
#print axioms FarmerJohnson.WeightedInterpolation.blockMean_inBox
#print axioms FarmerJohnson.WeightedInterpolation.blockMean_repeatedVertex
#print axioms FarmerJohnson.WeightedInterpolation.repeatedVertex_distance
#print axioms FarmerJohnson.WeightedInterpolation.repeatedMap_vertex
#print axioms FarmerJohnson.WeightedInterpolation.repeatedMap_contraction
#print axioms FarmerJohnson.WeightedInterpolation.normalized_repeatedMap_contraction
#print axioms FarmerJohnson.WeightedInterpolation.meshLength_pos
#print axioms FarmerJohnson.WeightedInterpolation.meshLength_bounds
