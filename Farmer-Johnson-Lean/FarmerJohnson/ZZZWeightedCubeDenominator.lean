import FarmerJohnson.ZZWeightedInterpolationRepeat

/-! Exact transfer of powered scalar test sums to the repeated-bit
cube, and comparison of denominators under a multiplicative relaxation
of the weights. -/
noncomputable section
open scoped BigOperators
namespace FarmerJohnson.WeightedInterpolation

variable {n : ℕ}

def weightedDist (w : Fin n → ℝ) (x y : Vertices n) : ℝ :=
  ∑ i, if x i=y i then 0 else w i

def WeightedScalarContract (w : Fin n → ℝ) (g : Vertices n → ℝ) : Prop :=
  ∀ x y, |g x-g y| ≤ weightedDist w x y

def ScaledCubeScalarContract (k : Fin n → ℕ) (τ : ℝ) (g : GridCube.BlockCube k → ℝ) : Prop :=
  ∀ x y, |g x-g y| ≤ τ*CubeInvariant.hammingDist x y

theorem weightedDist_nonneg (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i) (x y : Vertices n) :
    0 ≤ weightedDist w x y := by
  apply Finset.sum_nonneg
  intro i hi
  split
  · exact le_rfl
  · exact hw i

theorem weightedDist_repeated (k : Fin n → ℕ) (τ : ℝ) (x y : Vertices n) :
    weightedDist (fun i => τ*k i) x y =
      τ*CubeInvariant.hammingDist (repeatedVertex k x) (repeatedVertex k y) := by
  rw [repeatedVertex_distance]
  unfold weightedDist
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases h : x i=y i <;> simp [h]

theorem edgeBound_of_scalarContract (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i)
    (g : Vertices n → ℝ) (hg : WeightedScalarContract w g) : edgeBound w g := by
  intro j x y h
  rw [Real.norm_eq_abs]
  apply (hg x y).trans
  unfold weightedDist
  rw [Finset.sum_eq_single j]
  · split
    · exact hw j
    · exact le_rfl
  · intro i hi hij
    rw [h i hij,if_pos rfl]
  · simp

theorem scalar_restrict_repeated (k : Fin n → ℕ) (τ : ℝ)
    (g : GridCube.BlockCube k → ℝ) (hg : ScaledCubeScalarContract k τ g) :
    WeightedScalarContract (fun i => τ*k i) (g ∘ repeatedVertex k) := by
  intro x y
  rw [weightedDist_repeated]
  exact hg _ _

theorem scalar_extend_repeated (k : Fin n → ℕ) (hk : ∀ i, 0 < k i)
    (τ : ℝ) (hτ : 0 ≤ τ) (g : Vertices n → ℝ)
    (hg : WeightedScalarContract (fun i => τ*k i) g) :
    ScaledCubeScalarContract k τ (repeatedMap k g) := by
  intro x y
  rw [← Real.norm_eq_abs]
  exact repeatedMap_contraction k hk _ τ hτ (fun _ => le_rfl) g
    (edgeBound_of_scalarContract _ (fun i => mul_nonneg hτ (Nat.cast_nonneg _)) _ hg) _ _

variable {J : Type*} [Fintype J]

def poweredScalarValues (w : Fin n → ℝ) (a : J → ℝ) (p : ℝ) (x y : J → Vertices n) : Set ℝ :=
  Set.range (fun g : {g : Vertices n → ℝ // WeightedScalarContract w g} =>
    ∑ j, a j * Real.rpow |g.val (x j)-g.val (y j)| p)

def poweredWeakDenominator (w : Fin n → ℝ) (a : J → ℝ) (p : ℝ) (x y : J → Vertices n) : ℝ :=
  sSup (poweredScalarValues w a p x y)

/-- The full range, not merely the supremum, of powered scalar test sums
is exactly preserved on repeated vertices. -/
theorem repeatedScalarValues_eq (k : Fin n → ℕ) (hk : ∀ i, 0 < k i)
    (τ : ℝ) (hτ : 0 ≤ τ) (a : J → ℝ) (p : ℝ) (x y : J → Vertices n) :
    Set.range (fun g : {g : GridCube.BlockCube k → ℝ // ScaledCubeScalarContract k τ g} =>
      ∑ j, a j*Real.rpow |g.val (repeatedVertex k (x j))-g.val (repeatedVertex k (y j))| p) =
    poweredScalarValues (fun i => τ*k i) a p x y := by
  unfold poweredScalarValues
  ext v
  constructor
  · rintro ⟨g,rfl⟩
    exact ⟨⟨g.val ∘ repeatedVertex k, scalar_restrict_repeated k τ g.val g.property⟩,rfl⟩
  · rintro ⟨g,rfl⟩
    refine ⟨⟨repeatedMap k g.val,scalar_extend_repeated k hk τ hτ g.val g.property⟩,?_⟩
    simp only [repeatedMap_vertex k hk]

theorem repeatedWeakDenominator_eq (k : Fin n → ℕ) (hk : ∀ i, 0 < k i)
    (τ : ℝ) (hτ : 0 ≤ τ) (a : J → ℝ) (p : ℝ) (x y : J → Vertices n) :
    sSup (Set.range (fun g : {g : GridCube.BlockCube k → ℝ // ScaledCubeScalarContract k τ g} =>
      ∑ j, a j*Real.rpow |g.val (repeatedVertex k (x j))-g.val (repeatedVertex k (y j))| p)) =
    poweredWeakDenominator (fun i => τ*k i) a p x y := by
  unfold poweredWeakDenominator
  rw [repeatedScalarValues_eq k hk τ hτ]

omit [Fintype J] in
theorem weightedDist_le_scaled (w v : Fin n → ℝ) (c : ℝ) (h : ∀ i, v i ≤ c*w i)
    (x y : Vertices n) :
    weightedDist v x y ≤ c*weightedDist w x y := by
  unfold weightedDist
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  by_cases hxy : x i=y i <;> simp [hxy,h]

omit [Fintype J] in
theorem scalar_contract_rescale (w v : Fin n → ℝ) (c : ℝ) (hc : 0 < c)
    (h : ∀ i, v i ≤ c*w i) (g : Vertices n → ℝ) (hg : WeightedScalarContract v g) :
    WeightedScalarContract w (fun x => g x/c) := by
  intro x y
  rw [← sub_div,abs_div,abs_of_nonneg hc.le]
  apply (div_le_iff₀ hc).mpr
  rw [mul_comm]
  exact (hg x y).trans (weightedDist_le_scaled w v c h x y)

theorem poweredScalarValues_nonempty (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i)
    (a : J → ℝ) (p : ℝ) (x y : J → Vertices n) :
    (poweredScalarValues w a p x y).Nonempty := by
  refine ⟨_,⟨⟨fun _ => 0,?_⟩,rfl⟩⟩
  intro x y
  simpa using weightedDist_nonneg w hw x y

theorem poweredScalarValues_bddAbove (w : Fin n → ℝ) (a : J → ℝ) (ha : ∀ j, 0 ≤ a j)
    (p : ℝ) (hp : 0 ≤ p) (x y : J → Vertices n) :
    BddAbove (poweredScalarValues w a p x y) := by
  refine ⟨∑ j, a j*Real.rpow (weightedDist w (x j) (y j)) p,?_⟩
  rintro _ ⟨g,rfl⟩
  exact Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (abs_nonneg _) (g.property _ _) hp) (ha j))

/-- If every relaxed weight is at most c times its original weight,
the powered scalar denominator increases by at most c^p. -/
theorem poweredWeakDenominator_weight_compare (w v : Fin n → ℝ)
    (hv : ∀ i, 0 ≤ v i) (c : ℝ) (hc : 0 < c) (h : ∀ i, v i ≤ c*w i)
    (a : J → ℝ) (ha : ∀ j, 0 ≤ a j) (p : ℝ) (hp : 0 ≤ p)
    (x y : J → Vertices n) :
    poweredWeakDenominator v a p x y ≤ Real.rpow c p*poweredWeakDenominator w a p x y := by
  unfold poweredWeakDenominator
  apply csSup_le (poweredScalarValues_nonempty v hv a p x y)
  rintro _ ⟨g,rfl⟩
  let f : {f : Vertices n → ℝ // WeightedScalarContract w f} :=
    ⟨fun x => g.val x/c,scalar_contract_rescale w v c hc h g.val g.property⟩
  have hg (j : J) : |g.val (x j)-g.val (y j)| = c*|f.val (x j)-f.val (y j)| := by
    change _ = c*|g.val (x j)/c-g.val (y j)/c|
    rw [← sub_div,abs_div,abs_of_nonneg hc.le]
    field_simp
  have heq : (∑ j, a j*Real.rpow |g.val (x j)-g.val (y j)| p) =
      Real.rpow c p * ∑ j, a j*Real.rpow |f.val (x j)-f.val (y j)| p := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [hg j]
    change a j*(c*|f.val (x j)-f.val (y j)|)^p = c^p*(a j*|f.val (x j)-f.val (y j)|^p)
    rw [Real.mul_rpow hc.le (abs_nonneg _)]
    ring
  change (∑ j, a j*Real.rpow |g.val (x j)-g.val (y j)| p) ≤ _
  rw [heq]
  exact mul_le_mul_of_nonneg_left
    (le_csSup (poweredScalarValues_bddAbove w a ha p hp x y) ⟨f,rfl⟩)
    (Real.rpow_nonneg hc.le p)

end FarmerJohnson.WeightedInterpolation
end

#print axioms FarmerJohnson.WeightedInterpolation.weightedDist_repeated
#print axioms FarmerJohnson.WeightedInterpolation.edgeBound_of_scalarContract
#print axioms FarmerJohnson.WeightedInterpolation.scalar_extend_repeated
#print axioms FarmerJohnson.WeightedInterpolation.repeatedScalarValues_eq
#print axioms FarmerJohnson.WeightedInterpolation.repeatedWeakDenominator_eq
#print axioms FarmerJohnson.WeightedInterpolation.scalar_contract_rescale
#print axioms FarmerJohnson.WeightedInterpolation.poweredScalarValues_bddAbove
#print axioms FarmerJohnson.WeightedInterpolation.poweredWeakDenominator_weight_compare
