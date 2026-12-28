import FarmerJohnson.CubeInvariant

/-! The block encoding of finite integer grids into a Hamming cube.
The coordinate-sum retraction and its Lipschitz estimate are the
geometric ingredient in the paper's Hamming testing formula. -/
noncomputable section
open scoped BigOperators

namespace FarmerJohnson.GridCube

variable {ι : Type*}

abbrev Block (m : ι → ℕ) := Sigma fun i => Fin (m i)
abbrev BlockCube (m : ι → ℕ) := Block m → Bool

def bit (b : Bool) : ℝ := if b then 1 else 0

def encode (m x : ι → ℕ) : BlockCube m :=
  fun ij => decide (ij.2.val < x ij.1)

def decode (m : ι → ℕ) (z : BlockCube m) : ι → ℝ :=
  fun i => ∑ j : Fin (m i), bit (z ⟨i,j⟩)

theorem bit_abs_sub (b c : Bool) : |bit b-bit c| = if b=c then 0 else 1 := by
  cases b <;> cases c <;> norm_num [bit]

/-- Each successive integer is encoded by one extra leading one. -/
theorem decode_encode (m x : ι → ℕ) (hx : ∀ i, x i ≤ m i) :
    decode m (encode m x) = fun i => (x i:ℝ) := by
  funext i
  change (∑ j : Fin (m i), bit (decide (j.val < x i)))=(x i:ℝ)
  simp only [bit, decide_eq_true_eq]
  rw [Fin.sum_univ_eq_sum_range (fun j => if j < x i then (1:ℝ) else 0)]
  rw [← Finset.sum_filter]
  have heq : (Finset.range (m i)).filter (fun j => j<x i) = Finset.range (x i) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    have h := hx i
    omega
  rw [heq]
  simp

variable [Fintype ι]

def gridDist (x y : ι → ℝ) : ℝ := ∑ i, |x i-y i|

/-- The full coordinate-sum decoding map is contractive. -/
theorem decode_contraction (m : ι → ℕ) (z w : BlockCube m) :
    gridDist (decode m z) (decode m w) ≤ CubeInvariant.hammingDist z w := by
  unfold gridDist CubeInvariant.hammingDist
  rw [Fintype.sum_sigma]
  apply Finset.sum_le_sum
  intro i hi
  change |(∑ j : Fin (m i), bit (z ⟨i,j⟩))-(∑ j : Fin (m i), bit (w ⟨i,j⟩))| ≤ _
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ j : Fin (m i), |bit (z ⟨i,j⟩)-bit (w ⟨i,j⟩)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = _ := by simp only [bit_abs_sub]

/-- The encoding preserves Manhattan distance exactly. -/
theorem encode_isometry (m x y : ι → ℕ) (hx : ∀ i, x i ≤ m i) (hy : ∀ i, y i ≤ m i) :
    CubeInvariant.hammingDist (encode m x) (encode m y) =
      gridDist (fun i => (x i:ℝ)) (fun i => (y i:ℝ)) := by
  classical
  unfold CubeInvariant.hammingDist gridDist
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro i hi
  have hx' := congrFun (decode_encode m x hx) i
  have hy' := congrFun (decode_encode m y hy) i
  change (∑ j : Fin (m i), bit (encode m x ⟨i,j⟩)) = (x i:ℝ) at hx'
  change (∑ j : Fin (m i), bit (encode m y ⟨i,j⟩)) = (y i:ℝ) at hy'
  change (∑ j : Fin (m i), if encode m x ⟨i,j⟩ = encode m y ⟨i,j⟩ then 0 else 1) = |(x i:ℝ)-(y i:ℝ)|
  rw [← hx', ← hy', ← Finset.sum_sub_distrib]
  by_cases hxy : x i ≤ y i
  · have hpt (j : Fin (m i)) : bit (encode m x ⟨i,j⟩) ≤ bit (encode m y ⟨i,j⟩) := by
      by_cases hjx : j.val < x i
      · have hjy : j.val < y i := lt_of_lt_of_le hjx hxy
        simp [encode, bit, hjx, hjy]
      · by_cases hjy : j.val < y i <;> simp [encode, bit, hjx, hjy]
    rw [abs_of_nonpos (Finset.sum_nonpos fun j _ => sub_nonpos.mpr (hpt j)), ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    rw [← bit_abs_sub, abs_of_nonpos (sub_nonpos.mpr (hpt j))]
  · have hyx : y i ≤ x i := le_of_lt (lt_of_not_ge hxy)
    have hpt (j : Fin (m i)) : bit (encode m y ⟨i,j⟩) ≤ bit (encode m x ⟨i,j⟩) := by
      by_cases hjy : j.val < y i
      · have hjx : j.val < x i := lt_of_lt_of_le hjy hyx
        simp [encode, bit, hjx, hjy]
      · by_cases hjx : j.val < x i <;> simp [encode, bit, hjx, hjy]
    rw [abs_of_nonneg (Finset.sum_nonneg fun j _ => sub_nonneg.mpr (hpt j))]
    apply Finset.sum_congr rfl
    intro j hj
    rw [← bit_abs_sub, abs_of_nonneg (sub_nonneg.mpr (hpt j))]

/-- Affine decoding maps a bit cube to the scaled grid. -/
def affineDecode (m : ι → ℕ) (a : ι → ℝ) (δ : ℝ) (z : BlockCube m) : ι → ℝ :=
  fun i => a i+δ*decode m z i

omit [Fintype ι] in
theorem affineDecode_encode (m x : ι → ℕ) (a : ι → ℝ) (δ : ℝ)
    (hx : ∀ i, x i ≤ m i) :
    affineDecode m a δ (encode m x) = fun i => a i+δ*x i := by
  unfold affineDecode
  rw [decode_encode m x hx]

theorem affineDecode_contraction (m : ι → ℕ) (a : ι → ℝ) (δ : ℝ) (hδ : 0 ≤ δ)
    (z w : BlockCube m) :
    gridDist (affineDecode m a δ z) (affineDecode m a δ w) ≤
      δ*CubeInvariant.hammingDist z w := by
  have heq : gridDist (affineDecode m a δ z) (affineDecode m a δ w) =
      δ*gridDist (decode m z) (decode m w) := by
    unfold gridDist
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    unfold affineDecode
    rw [show a i+δ*decode m z i-(a i+δ*decode m w i) =
      δ*(decode m z i-decode m w i) by ring, abs_mul, abs_of_nonneg hδ]
  rw [heq]
  exact mul_le_mul_of_nonneg_left (decode_contraction m z w) hδ

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- The normalized composition of a contraction with the affine
decoding map is a contraction on the entire Hamming cube. -/
theorem normalized_cube_contraction (m : ι → ℕ) (a : ι → ℝ) (δ : ℝ) (hδ : 0 < δ)
    (F : (ι → ℝ) → H) (hF : ∀ x y, ‖F x-F y‖ ≤ gridDist x y)
    (z w : BlockCube m) :
    ‖δ⁻¹ • F (affineDecode m a δ z)-δ⁻¹ • F (affineDecode m a δ w)‖ ≤
      CubeInvariant.hammingDist z w := by
  rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hδ.le)]
  calc
    _ ≤ δ⁻¹*gridDist (affineDecode m a δ z) (affineDecode m a δ w) :=
      mul_le_mul_of_nonneg_left (hF _ _) (inv_nonneg.mpr hδ.le)
    _ ≤ δ⁻¹*(δ*CubeInvariant.hammingDist z w) :=
      mul_le_mul_of_nonneg_left (affineDecode_contraction m a δ hδ.le z w) (inv_nonneg.mpr hδ.le)
    _ = _ := by rw [← mul_assoc, inv_mul_cancel₀ hδ.ne', one_mul]

end FarmerJohnson.GridCube
end

#print axioms FarmerJohnson.GridCube.decode_encode
#print axioms FarmerJohnson.GridCube.decode_contraction
#print axioms FarmerJohnson.GridCube.encode_isometry
#print axioms FarmerJohnson.GridCube.affineDecode_encode
#print axioms FarmerJohnson.GridCube.affineDecode_contraction
#print axioms FarmerJohnson.GridCube.normalized_cube_contraction
