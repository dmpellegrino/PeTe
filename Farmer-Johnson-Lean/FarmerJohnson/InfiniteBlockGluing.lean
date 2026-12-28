import FarmerJohnson.InfiniteL1Testing
import Mathlib.Analysis.Normed.Lp.lpSpace

/-! Gluing contractions on the blocks of an ℓ₁ direct sum.
The series converges absolutely, the resulting map is contractive,
and its restriction recovers every block exactly. This gives attainment
whenever the block summing constants have the desired supremum,
including an infinite supremum. -/
noncomputable section
open scoped ENNReal BigOperators
namespace FarmerJohnson.BlockGluing
open Summing

variable {E : ℕ → Type*} [∀ j, NormedAddCommGroup (E j)]
variable {H Y : Type*} [NormedAddCommGroup H] [CompleteSpace H] [PseudoMetricSpace Y]

abbrev L1Sum (E : ℕ → Type*) [∀ j, NormedAddCommGroup (E j)] := lp E 1

theorem norm_hasSum (z : L1Sum E) : HasSum (fun j => ‖z j‖) ‖z‖ := by
  simpa only [ENNReal.toReal_one,Real.rpow_one] using
    lp.hasSum_norm (p := 1) (by norm_num : 0 < (1:ENNReal).toReal) z

def glue (F : ∀ j, E j → H) (z : L1Sum E) : H := ∑' j, F j (z j)

omit [CompleteSpace H] in
theorem norm_map_le (F : ∀ j, E j → H) (hF : ∀ j, LipschitzWith 1 (F j))
    (h0 : ∀ j, F j 0 = 0) (j : ℕ) (z : E j) : ‖F j z‖ ≤ ‖z‖ := by
  have h := (hF j).dist_le_mul z 0
  simpa only [h0,dist_zero_right,NNReal.coe_one,one_mul] using h

omit [CompleteSpace H] in
theorem glue_absolute_summable (F : ∀ j, E j → H)
    (hF : ∀ j, LipschitzWith 1 (F j)) (h0 : ∀ j, F j 0 = 0) (z : L1Sum E) :
    Summable (fun j => ‖F j (z j)‖) :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => norm_map_le F hF h0 j (z j))
    (norm_hasSum z).summable

theorem glue_summable (F : ∀ j, E j → H)
    (hF : ∀ j, LipschitzWith 1 (F j)) (h0 : ∀ j, F j 0 = 0) (z : L1Sum E) :
    Summable (fun j => F j (z j)) :=
  (glue_absolute_summable F hF h0 z).of_norm

theorem glue_lipschitz (F : ∀ j, E j → H)
    (hF : ∀ j, LipschitzWith 1 (F j)) (h0 : ∀ j, F j 0 = 0) : LipschitzWith 1 (glue F) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [NNReal.coe_one,one_mul,dist_eq_norm,dist_eq_norm,glue,glue,← Summable.tsum_sub
    (glue_summable F hF h0 x) (glue_summable F hF h0 y)]
  have hnorm : HasSum (fun j => ‖x j-y j‖) ‖x-y‖ := by
    simpa only [lp.coeFn_sub,Pi.sub_apply] using norm_hasSum (x-y)
  have hle (j : ℕ) : ‖F j (x j)-F j (y j)‖ ≤ ‖x j-y j‖ := by
    simpa only [dist_eq_norm,NNReal.coe_one,one_mul] using (hF j).dist_le_mul (x j) (y j)
  have hs : Summable (fun j => ‖F j (x j)-F j (y j)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle hnorm.summable
  calc
    _ ≤ ∑' j, ‖F j (x j)-F j (y j)‖ := norm_tsum_le_tsum_norm hs
    _ ≤ ∑' j, ‖x j-y j‖ := Summable.tsum_mono hs hnorm.summable hle
    _ = ‖x-y‖ := hnorm.tsum_eq

omit [CompleteSpace H] in
theorem glue_single (F : ∀ j, E j → H) (h0 : ∀ j, F j 0 = 0) (j : ℕ) (z : E j) :
    glue F (lp.single 1 j z) = F j z := by
  unfold glue
  rw [tsum_eq_single j]
  · rw [lp.single_apply,Pi.single_eq_same]
  · intro i hi
    rw [lp.single_apply_ne 1 j z hi,h0]

omit [CompleteSpace H] in
theorem glue_zero (F : ∀ j, E j → H) (h0 : ∀ j, F j 0 = 0) : glue F 0 = 0 := by
  unfold glue
  simp only [lp.coeFn_zero,Pi.zero_apply,h0,tsum_zero]

theorem single_isometry (j : ℕ) : Isometry (lp.single (E := E) 1 j) := by
  apply isometry_iff_dist_eq.mpr
  intro x y
  rw [dist_eq_norm,dist_eq_norm,← lp.single_sub,lp.norm_single (by norm_num : (0:ENNReal)<1)]

omit [CompleteSpace H] in
/-- All the block summing norms are lower bounds for the glued map's
extended Lipschitz summing norm. -/
theorem block_piLExtended_le_glue (T : H → Y) (F : ∀ j, E j → H)
    (h0 : ∀ j, F j 0 = 0) (j : ℕ) (p : ℝ) (hp : 0 < p) :
    piLExtended (T ∘ F j) p ≤ piLExtended (T ∘ glue F) p := by
  have h := piLExtended_precompose (T ∘ glue F) (lp.single (E := E) 1 j)
    (single_isometry (E := E) j).lipschitz p hp
  have heq : (T ∘ glue F) ∘ lp.single (E := E) 1 j = T ∘ F j := by
    funext z
    simp only [Function.comp_apply,glue_single F h0]
  rwa [heq] at h

theorem glue_piLExtended_between (T : H → Y) (F : ∀ j, E j → H)
    (hF : ∀ j, LipschitzWith 1 (F j)) (h0 : ∀ j, F j 0 = 0) (p : ℝ) (hp : 0 < p) :
    (⨆ j, piLExtended (T ∘ F j) p) ≤ piLExtended (T ∘ glue F) p ∧
      piLExtended (T ∘ glue F) p ≤ piLExtended T p :=
  ⟨iSup_le (fun j => block_piLExtended_le_glue T F h0 j p hp),
    piLExtended_precompose T (glue F) (glue_lipschitz F hF h0) p hp⟩

/-- If a sequence of pointed block contractions recovers the extended
summing norm, the single glued contraction attains it exactly. -/
theorem glue_attains (T : H → Y) (F : ∀ j, E j → H)
    (hF : ∀ j, LipschitzWith 1 (F j)) (h0 : ∀ j, F j 0 = 0) (p : ℝ) (hp : 0 < p)
    (hsup : (⨆ j, piLExtended (T ∘ F j) p)=piLExtended T p) :
    piLExtended (T ∘ glue F) p = piLExtended T p := by
  obtain ⟨h₀,h₁⟩ := glue_piLExtended_between T F hF h0 p hp
  rw [hsup] at h₀
  exact le_antisymm h₁ h₀

end FarmerJohnson.BlockGluing
end

#print axioms FarmerJohnson.BlockGluing.norm_hasSum
#print axioms FarmerJohnson.BlockGluing.glue_absolute_summable
#print axioms FarmerJohnson.BlockGluing.glue_lipschitz
#print axioms FarmerJohnson.BlockGluing.glue_single
#print axioms FarmerJohnson.BlockGluing.glue_zero
#print axioms FarmerJohnson.BlockGluing.single_isometry
#print axioms FarmerJohnson.BlockGluing.block_piLExtended_le_glue
#print axioms FarmerJohnson.BlockGluing.glue_piLExtended_between
#print axioms FarmerJohnson.BlockGluing.glue_attains
