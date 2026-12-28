import FarmerJohnson.InfiniteBlockGluing

/-! Realize the countable sum of finite-dimensional real ℓ₁ blocks
inside actual ℓ₁ on ℕ, including empty blocks and finite total
dimension. Unused coordinates are discarded by a contraction. -/
noncomputable section
open scoped ENNReal BigOperators
namespace FarmerJohnson.BlockGluing
open Summing

abbrev FiniteBlock (n : ℕ → ℕ) (j : ℕ) := PiLp 1 (fun _ : Fin (n j) => ℝ)

def coordCode (n : ℕ → ℕ) (ij : Sigma fun j => Fin (n j)) : ℕ :=
  Encodable.encode ij

theorem coordCode_injective (n : ℕ → ℕ) : Function.Injective (coordCode n) :=
  Encodable.encode_injective

def readBlock (n : ℕ → ℕ) (z : RealL1) (j : ℕ) : FiniteBlock n j :=
  (WithLp.equiv 1 _).symm (fun i => z (coordCode n ⟨j,i⟩))

theorem readBlock_norm (n : ℕ → ℕ) (z : RealL1) (j : ℕ) :
    ‖readBlock n z j‖ = ∑ i : Fin (n j), ‖z (coordCode n ⟨j,i⟩)‖ := by
  rw [PiLp.norm_eq_of_L1]
  rfl

theorem readBlock_summable (n : ℕ → ℕ) (z : RealL1) :
    Summable (fun j => ‖readBlock n z j‖) := by
  have hs : Summable (fun ij : Sigma fun j => Fin (n j) => ‖z (coordCode n ij)‖) :=
    (norm_hasSum z).summable.comp_injective (coordCode_injective n)
  simpa only [readBlock_norm,tsum_fintype] using hs.sigma

def readAll (n : ℕ → ℕ) (z : RealL1) : L1Sum (FiniteBlock n) :=
  ⟨readBlock n z,memℓp_gen (by simpa only [ENNReal.toReal_one,Real.rpow_one] using readBlock_summable n z)⟩

theorem readAll_norm_le (n : ℕ → ℕ) (z : RealL1) : ‖readAll n z‖ ≤ ‖z‖ := by
  have hs : Summable (fun ij : Sigma fun j => Fin (n j) => ‖z (coordCode n ij)‖) :=
    (norm_hasSum z).summable.comp_injective (coordCode_injective n)
  rw [← (norm_hasSum (readAll n z)).tsum_eq,← (norm_hasSum z).tsum_eq]
  change (∑' j, ‖readBlock n z j‖) ≤ _
  simp only [readBlock_norm,← tsum_fintype]
  rw [← hs.tsum_sigma]
  exact Summable.tsum_le_tsum_of_inj (coordCode n) (coordCode_injective n)
    (fun _ _ => norm_nonneg _) (fun _ => le_rfl) hs (norm_hasSum z).summable

theorem readAll_sub (n : ℕ → ℕ) (x y : RealL1) :
    readAll n (x-y)=readAll n x-readAll n y := by
  apply lp.ext
  funext j
  change readBlock n (x-y) j = readBlock n x j-readBlock n y j
  apply (WithLp.equiv 1 _).injective
  funext i
  rfl

theorem readAll_contraction (n : ℕ → ℕ) : LipschitzWith 1 (readAll n) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [NNReal.coe_one,one_mul,dist_eq_norm,dist_eq_norm,← readAll_sub]
  exact readAll_norm_le n (x-y)

def insertBlock (n : ℕ → ℕ) (j : ℕ) (x : FiniteBlock n j) : RealL1 :=
  ∑ i : Fin (n j),lp.single 1 (coordCode n ⟨j,i⟩) (x i)

theorem insertBlock_contraction (n : ℕ → ℕ) (j : ℕ) : LipschitzWith 1 (insertBlock n j) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [NNReal.coe_one,one_mul,dist_eq_norm,dist_eq_norm,insertBlock,insertBlock,
    ← Finset.sum_sub_distrib]
  simp_rw [← lp.single_sub]
  apply (norm_sum_le _ _).trans
  simp_rw [lp.norm_single (by norm_num : (0:ENNReal)<1)]
  rw [PiLp.norm_eq_of_L1]
  rfl

/-- The inserted finite vector is read back exactly in its own block. -/
theorem insertBlock_coord_same (n : ℕ → ℕ) (j : ℕ) (x : FiniteBlock n j) (i : Fin (n j)) :
    insertBlock n j x (coordCode n ⟨j,i⟩)=x i := by
  unfold insertBlock
  rw [lp.coeFn_sum,Finset.sum_apply,Finset.sum_eq_single i]
  · simp only [lp.single_apply,Pi.single_eq_same]
  · intro k hk hki
    have hne : coordCode n ⟨j,i⟩ ≠ coordCode n ⟨j,k⟩ := by
      intro h
      have h' := coordCode_injective n h
      have : i=k := by simpa using h'
      exact hki this.symm
    rw [lp.single_apply_ne _ _ _ hne]
  · simp

theorem insertBlock_coord_other (n : ℕ → ℕ) (j k : ℕ) (hjk : k ≠ j)
    (x : FiniteBlock n j) (i : Fin (n k)) :
    insertBlock n j x (coordCode n ⟨k,i⟩)=0 := by
  unfold insertBlock
  rw [lp.coeFn_sum,Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro a ha
  apply lp.single_apply_ne
  intro h
  exact hjk (congrArg Sigma.fst (coordCode_injective n h))

/-- Reading an inserted vector agrees with the canonical single-block
embedding of the ℓ₁ direct sum. -/
theorem readAll_insertBlock (n : ℕ → ℕ) (j : ℕ) (x : FiniteBlock n j) :
    readAll n (insertBlock n j x)=lp.single 1 j x := by
  apply lp.ext
  funext k
  by_cases hkj : k=j
  · subst k
    rw [lp.single_apply,Pi.single_eq_same]
    change readBlock n (insertBlock n j x) j=x
    apply (WithLp.equiv 1 _).injective
    funext i
    exact insertBlock_coord_same n j x i
  · rw [lp.single_apply_ne _ _ _ hkj]
    change readBlock n (insertBlock n j x) k=0
    apply (WithLp.equiv 1 _).injective
    funext i
    exact insertBlock_coord_other n j k hkj x i

variable {H Y : Type*} [NormedAddCommGroup H] [CompleteSpace H] [PseudoMetricSpace Y]

def glueRealL1 (n : ℕ → ℕ) (F : ∀ j, FiniteBlock n j → H) : RealL1 → H :=
  glue F ∘ readAll n

theorem glueRealL1_contraction (n : ℕ → ℕ) (F : ∀ j, FiniteBlock n j → H)
    (hF : ∀ j, LipschitzWith 1 (F j)) (h0 : ∀ j, F j 0=0) :
    LipschitzWith 1 (glueRealL1 n F) := by
  simpa only [one_mul] using (glue_lipschitz F hF h0).comp (readAll_contraction n)

omit [CompleteSpace H] in
theorem glueRealL1_insert (n : ℕ → ℕ) (F : ∀ j, FiniteBlock n j → H)
    (h0 : ∀ j, F j 0=0) (j : ℕ) (x : FiniteBlock n j) :
    glueRealL1 n F (insertBlock n j x)=F j x := by
  unfold glueRealL1
  simp only [Function.comp_apply,readAll_insertBlock,glue_single F h0]

/-- The glued map on actual scalar ℓ₁ attains the common supremum
provided the pointed finite-coordinate maps recover it. -/
theorem glueRealL1_attains (T : H → Y) (n : ℕ → ℕ) (F : ∀ j, FiniteBlock n j → H)
    (hF : ∀ j, LipschitzWith 1 (F j)) (h0 : ∀ j, F j 0=0)
    (p : ℝ) (hp : 0 < p) (hsup : (⨆ j, piLExtended (T ∘ F j) p)=piLExtended T p) :
    piLExtended (T ∘ glueRealL1 n F) p=piLExtended T p := by
  apply le_antisymm (piLExtended_precompose T _ (glueRealL1_contraction n F hF h0) p hp)
  rw [← hsup]
  apply iSup_le
  intro j
  have h := piLExtended_precompose (T ∘ glueRealL1 n F) (insertBlock n j)
    (insertBlock_contraction n j) p hp
  have heq : (T ∘ glueRealL1 n F) ∘ insertBlock n j = T ∘ F j := by
    funext x
    simp only [Function.comp_apply,glueRealL1_insert n F h0]
  rwa [heq] at h

end FarmerJohnson.BlockGluing
end

#print axioms FarmerJohnson.BlockGluing.coordCode_injective
#print axioms FarmerJohnson.BlockGluing.readAll_norm_le
#print axioms FarmerJohnson.BlockGluing.readAll_contraction
#print axioms FarmerJohnson.BlockGluing.insertBlock_contraction
#print axioms FarmerJohnson.BlockGluing.readAll_insertBlock
#print axioms FarmerJohnson.BlockGluing.glueRealL1_contraction
#print axioms FarmerJohnson.BlockGluing.glueRealL1_insert
#print axioms FarmerJohnson.BlockGluing.glueRealL1_attains
