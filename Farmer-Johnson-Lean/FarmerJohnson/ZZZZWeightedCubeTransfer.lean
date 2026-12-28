import FarmerJohnson.ZZZWeightedCubeDenominator
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! The ordinary finite Hamming-cube tests imply the weighted tests.
The proof uses an explicit repeated-bit map, scalar test rescaling,
and the limit of the ceiling approximations to the weights. -/
noncomputable section
open scoped BigOperators Topology
open Filter
namespace FarmerJohnson.WeightedInterpolation

variable {I J : Type*} [Fintype I] [Fintype J]

def OrdinaryScalarContract (g : (I → Bool) → ℝ) : Prop :=
  ∀ x y, |g x-g y| ≤ CubeInvariant.hammingDist x y

def ordinaryScalarValues (a : J → ℝ) (p : ℝ) (x y : J → I → Bool) : Set ℝ :=
  Set.range (fun g : {g : (I → Bool) → ℝ // OrdinaryScalarContract g} =>
    ∑ j, a j*Real.rpow |g.val (x j)-g.val (y j)| p)

def ordinaryWeakDenominator (a : J → ℝ) (p : ℝ) (x y : J → I → Bool) : ℝ :=
  sSup (ordinaryScalarValues a p x y)

theorem ordinaryScalarValues_nonempty (a : J → ℝ) (p : ℝ) (x y : J → I → Bool) :
    (ordinaryScalarValues a p x y).Nonempty := by
  refine ⟨_,⟨⟨fun _ => 0,?_⟩,rfl⟩⟩
  intro x y
  simp only [sub_self,abs_zero]
  unfold CubeInvariant.hammingDist
  exact Finset.sum_nonneg fun i _ => by split <;> norm_num

variable {n : ℕ}

omit [Fintype I] in
/-- Every ordinary scalar test on the repeated-bit vertices, multiplied
by τ, is a scalar test for the relaxed weighted metric. -/
theorem ordinaryDenominator_mul_le_weighted (k : Fin n → ℕ) (τ : ℝ) (hτ : 0 < τ)
    (a : J → ℝ) (ha : ∀ j, 0 ≤ a j) (p : ℝ) (hp : 0 ≤ p)
    (x y : J → Vertices n) :
    Real.rpow τ p*ordinaryWeakDenominator a p
        (fun j => repeatedVertex k (x j)) (fun j => repeatedVertex k (y j)) ≤
      poweredWeakDenominator (fun i => τ*k i) a p x y := by
  have hτp : 0 < Real.rpow τ p := Real.rpow_pos_of_pos hτ _
  rw [mul_comm]
  apply (le_div_iff₀ hτp).mp
  unfold ordinaryWeakDenominator
  apply csSup_le (ordinaryScalarValues_nonempty _ _ _ _)
  rintro _ ⟨g,rfl⟩
  apply (le_div_iff₀ hτp).mpr
  let f : {f : Vertices n → ℝ // WeightedScalarContract (fun i => τ*k i) f} :=
    ⟨fun v => τ*g.val (repeatedVertex k v),by
      intro v u
      rw [← mul_sub,abs_mul,abs_of_nonneg hτ.le,weightedDist_repeated]
      exact mul_le_mul_of_nonneg_left (g.property _ _) hτ.le⟩
  have hsum : (∑ j, a j*Real.rpow |g.val (repeatedVertex k (x j))-
      g.val (repeatedVertex k (y j))| p)*Real.rpow τ p =
      ∑ j, a j*Real.rpow |f.val (x j)-f.val (y j)| p := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j hj
    change _ = a j*Real.rpow |τ*g.val (repeatedVertex k (x j))-
      τ*g.val (repeatedVertex k (y j))| p
    rw [← mul_sub,abs_mul,abs_of_nonneg hτ.le]
    change a j*|g.val (repeatedVertex k (x j))-g.val (repeatedVertex k (y j))|^p*τ^p =
      a j*(τ*|g.val (repeatedVertex k (x j))-g.val (repeatedVertex k (y j))|)^p
    rw [Real.mul_rpow hτ.le (abs_nonneg _)]
    ring
  change (∑ j, a j*Real.rpow |g.val (repeatedVertex k (x j))-
      g.val (repeatedVertex k (y j))| p)*Real.rpow τ p ≤ _
  rw [hsum]
  exact le_csSup (poweredScalarValues_bddAbove _ a ha p hp x y) ⟨f,rfl⟩

variable {H Y : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The powered constant tested on ordinary Hamming cubes with finite
coordinate sets and the given finite list of test pairs. -/
def OrdinaryCubePoweredBound (J : Type*) [Fintype J] (U : H →ₗ[ℝ] Y) (p C : ℝ) : Prop :=
  ∀ (I : Type) [Fintype I] (B : (I → Bool) → H),
    (∀ z v, ‖B z-B v‖ ≤ CubeInvariant.hammingDist z v) →
    ∀ (a : J → ℝ), (∀ j, 0 ≤ a j) → ∀ (x y : J → I → Bool),
      (∑ j, a j*Real.rpow ‖U (B (x j))-U (B (y j))‖ p) ≤
        C*ordinaryWeakDenominator a p x y

omit [Fintype I] in
/-- At a fixed mesh size, the ordinary bound implies the same powered
bound with the rounded-up weighted scalar denominator. -/
theorem weighted_mesh_transfer (U : H →ₗ[ℝ] Y) (p C : ℝ) (hp : 0 ≤ p) (hC : 0 ≤ C)
    (hOrd : OrdinaryCubePoweredBound J U p C)
    (w : Fin n → ℝ) (k : Fin n → ℕ) (hk : ∀ i, 0 < k i)
    (τ : ℝ) (hτ : 0 < τ) (hkw : ∀ i, w i ≤ τ*k i)
    (A : Vertices n → H) (hA : edgeBound w A)
    (a : J → ℝ) (ha : ∀ j, 0 ≤ a j) (x y : J → Vertices n) :
    (∑ j, a j*Real.rpow ‖U (A (x j))-U (A (y j))‖ p) ≤
      C*poweredWeakDenominator (fun i => τ*k i) a p x y := by
  let B : GridCube.BlockCube k → H := fun z => τ⁻¹ • repeatedMap k A z
  have hB z v : ‖B z-B v‖ ≤ CubeInvariant.hammingDist z v :=
    normalized_repeatedMap_contraction k hk w τ hτ hkw A hA z v
  have hO := hOrd (GridCube.Block k) B hB a ha
    (fun j => repeatedVertex k (x j)) (fun j => repeatedVertex k (y j))
  have hscale (z : Vertices n) : U (A z) = τ • U (B (repeatedVertex k z)) := by
    simp only [B,repeatedMap_vertex k hk,map_smul,smul_smul,mul_inv_cancel₀ hτ.ne',one_smul]
  have hsum : (∑ j, a j*Real.rpow ‖U (A (x j))-U (A (y j))‖ p) =
      Real.rpow τ p * ∑ j, a j*Real.rpow
        ‖U (B (repeatedVertex k (x j)))-U (B (repeatedVertex k (y j)))‖ p := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [hscale (x j), hscale (y j),← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg hτ.le]
    change a j*(τ*‖U (B (repeatedVertex k (x j)))-U (B (repeatedVertex k (y j)))‖)^p =
      τ^p*(a j*‖U (B (repeatedVertex k (x j)))-U (B (repeatedVertex k (y j)))‖^p)
    rw [Real.mul_rpow hτ.le (norm_nonneg _)]
    ring
  rw [hsum]
  calc
    _ ≤ Real.rpow τ p*(C*ordinaryWeakDenominator a p
        (fun j => repeatedVertex k (x j)) (fun j => repeatedVertex k (y j))) :=
      mul_le_mul_of_nonneg_left hO (Real.rpow_nonneg hτ.le p)
    _ = C*(Real.rpow τ p*ordinaryWeakDenominator a p
        (fun j => repeatedVertex k (x j)) (fun j => repeatedVertex k (y j))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (ordinaryDenominator_mul_le_weighted k τ hτ a ha p hp x y) hC

omit [Fintype I] [Fintype J] in
theorem exists_positive_common_lower (w : Fin n → ℝ) (hw : ∀ i, 0 < w i) :
    ∃ m : ℝ, 0 < m ∧ ∀ i, m ≤ w i := by
  by_cases h : Nonempty (Fin n)
  · letI := h
    have hn : (Finset.univ : Finset (Fin n)).Nonempty := Finset.univ_nonempty
    obtain ⟨i,hi,hmin⟩ := Finset.exists_min_image Finset.univ w hn
    exact ⟨w i,hw i,fun j => hmin j (Finset.mem_univ j)⟩
  · exact ⟨1,zero_lt_one,fun i => (h ⟨i⟩).elim⟩

omit [Fintype I] [Fintype J] in
theorem mesh_relative_approx (w : Fin n → ℝ) (hw : ∀ i, 0 < w i)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ τ : ℝ, 0 < τ ∧ ∃ k : Fin n → ℕ, (∀ i, 0 < k i) ∧
      (∀ i, w i ≤ τ*k i) ∧ (∀ i, τ*k i ≤ (1+ε)*w i) := by
  obtain ⟨m,hm,hmw⟩ := exists_positive_common_lower w hw
  let τ := ε*m
  have hτ : 0 < τ := mul_pos hε hm
  let k : Fin n → ℕ := fun i => meshLength (w i) τ
  refine ⟨τ,hτ,k,(fun i => meshLength_pos _ _ (hw i) hτ),
    (fun i => (meshLength_bounds _ _ (hw i) hτ).1),?_⟩
  intro i
  have hb := (meshLength_bounds (w i) τ (hw i) hτ).2
  have hεm := mul_le_mul_of_nonneg_left (hmw i) hε.le
  change τ*k i ≤ (1+ε)*w i
  calc
    _ ≤ w i+τ := hb.le
    _ ≤ _ := by dsimp [τ]; nlinarith

omit [Fintype I] in
/-- Removing the mesh by right continuity at zero recovers the same
powered constant on every finite positive weighted Hamming cube. -/
theorem weighted_cube_powered_bound (U : H →ₗ[ℝ] Y) (p C : ℝ) (hp : 0 ≤ p) (hC : 0 ≤ C)
    (hOrd : OrdinaryCubePoweredBound J U p C)
    (w : Fin n → ℝ) (hw : ∀ i, 0 < w i) (A : Vertices n → H) (hA : edgeBound w A)
    (a : J → ℝ) (ha : ∀ j, 0 ≤ a j) (x y : J → Vertices n) :
    (∑ j, a j*Real.rpow ‖U (A (x j))-U (A (y j))‖ p) ≤
      C*poweredWeakDenominator w a p x y := by
  let N := ∑ j, a j*Real.rpow ‖U (A (x j))-U (A (y j))‖ p
  let D := poweredWeakDenominator w a p x y
  have hεbound (ε : ℝ) (hε : 0 < ε) : N ≤ C*((1+ε)^p*D) := by
    obtain ⟨τ,hτ,k,hk,hkw,hrel⟩ := mesh_relative_approx w hw ε hε
    have hfirst := weighted_mesh_transfer U p C hp hC hOrd w k hk τ hτ hkw A hA a ha x y
    have hsecond := poweredWeakDenominator_weight_compare w (fun i => τ*k i)
      (fun i => mul_nonneg hτ.le (Nat.cast_nonneg _)) (1+ε) (by linarith) hrel a ha p hp x y
    exact hfirst.trans (mul_le_mul_of_nonneg_left hsecond hC)
  let l := nhdsWithin (0:ℝ) (Set.Ioi 0)
  haveI : l.NeBot := nhdsWithin_Ioi_neBot (le_refl (0:ℝ))
  have hcont : ContinuousAt (fun ε : ℝ => (1+ε)^p) 0 :=
    (Real.continuous_rpow_const hp).continuousAt.comp (continuousAt_const.add continuousAt_id)
  have hlim : Tendsto (fun ε : ℝ => C*((1+ε)^p*D)) l (𝓝 (C*D)) := by
    have h := tendsto_nhdsWithin_of_tendsto_nhds
      ((hcont.tendsto.mul_const D).const_mul C) (s := Set.Ioi 0)
    simpa only [add_zero,Real.one_rpow,one_mul] using h
  have hconst : Tendsto (fun _ : ℝ => N) l (𝓝 N) := tendsto_const_nhds
  apply le_of_tendsto_of_tendsto hconst hlim
  filter_upwards [self_mem_nhdsWithin (a := (0:ℝ)) (s := Set.Ioi 0)] with ε hε
  exact hεbound ε hε

end FarmerJohnson.WeightedInterpolation
end

#print axioms FarmerJohnson.WeightedInterpolation.ordinaryDenominator_mul_le_weighted
#print axioms FarmerJohnson.WeightedInterpolation.weighted_mesh_transfer
#print axioms FarmerJohnson.WeightedInterpolation.exists_positive_common_lower
#print axioms FarmerJohnson.WeightedInterpolation.mesh_relative_approx
#print axioms FarmerJohnson.WeightedInterpolation.weighted_cube_powered_bound
