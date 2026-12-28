import FarmerJohnson.CKSmoothSupBlocks
import FarmerJohnson.CKFullGlue
import FarmerJohnson.ExponentMonotonicity
import FarmerJohnson.DRFrameDeduction
import FarmerJohnson.HilbertSmoothFailure

/-! The smooth compact-range C(K) counterexample, conditional only on
the same graph availability and the identity's Dvoretzky--Rogers
nonsummability (proved separately for the actual Hilbert space ℓ₂). -/
open scoped BigOperators NNReal ENNReal ContDiff
open Filter Topology Set
namespace FarmerJohnson.CK
open Summing
noncomputable section

variable {G V : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [PseudoMetricSpace V]

/-- Horizontal dilation costs precisely its Lipschitz factor in the
summing inequality. This is used for the affine chart with scale 2. -/
theorem admissible_horizontal_dilation (g : G → V) (r p C : ℝ) (hr : 0 < r)
    (hp : 0 < p) (hC : 0 ≤ C) (h : Admissible g p C) :
    Admissible (fun z => g (r • z)) p (r*C) := by
  rw [admissible_iff_powered_rpow _ p C hp hC] at h
  rw [admissible_iff_powered_rpow _ p (r*C) hp (mul_nonneg hr.le hC)]
  intro k u v a ha
  have H := h k (fun i => r • u i) (fun i => r • v i) a ha
  change poweredNumerator (fun z => g (r • z)) u v a p ≤
    (r*C)^p * poweredDenominator u v a p
  calc
    _ ≤ C^p * poweredDenominator (fun i => r • u i) (fun i => r • v i) a p := H
    _ ≤ C^p * (r^p * poweredDenominator u v a p) :=
      mul_le_mul_of_nonneg_left (Mollification.poweredDenominator_scaled_le r hr u v a ha p hp)
        (Real.rpow_nonneg hC _)
    _ = _ := by rw [Real.mul_rpow hr.le hC]; ring

variable {K X : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K] [Infinite K]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

set_option maxHeartbeats 1000000 in
theorem exists_ck_smooth_all_failure_of_graphs (hpackages : FiberSupTestAvailable X)
    (htop : ∀ j : ℕ, piLExtended (id : X → X) ((j:ℝ)+1) = ⊤) :
    ∃ F : C(K,ℝ) → X, ContDiff ℝ ∞ F ∧ LipschitzWith 1 F ∧ F 0 = 0 ∧
      IsCompact (closure (range F)) ∧ ∀ p : ℝ, 1 ≤ p → piLExtended F p = ⊤ := by
  classical
  let M (j : ℕ) : ℝ := ((j:ℝ)+1)⁻¹
  have hM (j : ℕ) : 0 < M j := by dsimp [M]; positivity
  have hlim : Tendsto M atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  have hblk (j : ℕ) : ∃ n : ℕ, ∃ f : (Fin n → ℝ) → X, ContDiff ℝ ∞ f ∧
      LipschitzWith 1 f ∧ (∀ x, ‖f x‖ ≤ M j) ∧ IsCompact (closure (range f)) ∧
      ENNReal.ofReal (2*((j:ℝ)+1)) < piLExtended f ((j:ℝ)+1) :=
    exists_small_smooth_supBlock _ _ _ (by have H : 0≤(j:ℝ) := Nat.cast_nonneg _; linarith)
      (by positivity) (hM j) hpackages (by rw [htop j]; exact ENNReal.ofReal_lt_top)
  choose n H hHd hHL hHb hHc hHv using hblk
  let b : ℕ → NNReal := fun _ => 2
  let t : K := Classical.choice (inferInstance : Nonempty K)
  obtain ⟨F,hFd,hFL,hF0,hcharts,hcompact⟩ :=
    ck_glue_full t n b H M (fun _ => by norm_num [b]) hHd hHL hHb
  refine ⟨F,hFd,hFL,hF0,hcompact hHc hlim,?_⟩
  intro p hp
  by_contra hneq
  let P := piLExtended F p
  have hP : ENNReal.ofReal P.toReal = P := ENNReal.ofReal_toReal hneq
  obtain ⟨j,hj⟩ := exists_nat_gt (max p P.toReal)
  have hpj : p ≤ (j:ℝ)+1 := by linarith [le_max_left p P.toReal]
  have hCj : P.toReal < (j:ℝ)+1 := by linarith [le_max_right p P.toReal]
  have hj0 : (0:ℝ) < (j:ℝ)+1 := by positivity
  have hmono := piLExtended_exponent_mono F p ((j:ℝ)+1) (by linarith) hpj
  have hFgood : Admissible F ((j:ℝ)+1) P.toReal :=
    (piLExtended_le_iff_admissible F _ _ hj0 ENNReal.toReal_nonneg).mp (hmono.trans_eq hP.symm)
  obtain ⟨A,f₀,hA,hchart⟩ := hcharts j
  let J : (Fin (n j) → ℝ) → C(K,ℝ) := fun z => f₀+A z
  have hgood : Admissible (F ∘ J) ((j:ℝ)+1) P.toReal :=
    admissible_precompose F J hA.lipschitz _ _ hj0 ENNReal.toReal_nonneg hFgood
  have hbig := admissible_horizontal_dilation (F ∘ J) 2 ((j:ℝ)+1) P.toReal
    (by norm_num) hj0 ENNReal.toReal_nonneg hgood
  have he : (fun z => (F ∘ J) ((2:ℝ) • z)) = H j := by
    funext z
    change F (f₀+A ((2:ℝ) • z)) = H j z
    exact hchart z
  rw [he] at hbig
  have Hle := piLExtended_le_of_admissible (H j) _ (2*P.toReal)
    (by positivity) hbig
  have Hbad := (hHv j).le.trans Hle
  exact (not_le_of_gt (by linarith : 2*P.toReal < 2*((j:ℝ)+1)))
    ((ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ 2*P.toReal)).mp Hbad)

/-- Dvoretzky--Rogers frame condition in its formalized version implies
the smooth C(K) failure. -/
theorem exists_ck_smooth_all_failure_of_frames (hpackages : FiberSupTestAvailable X)
    (b : ℝ) (hb : 0 < b) (hf : ∀ n : ℕ, 0 < n → DR.Frame (X := X) n b) :
    ∃ F : C(K,ℝ) → X, ContDiff ℝ ∞ F ∧ LipschitzWith 1 F ∧ F 0 = 0 ∧
      IsCompact (closure (range F)) ∧ ∀ p : ℝ, 1 ≤ p → piLExtended F p = ⊤ := by
  apply exists_ck_smooth_all_failure_of_graphs hpackages
  intro j
  have hp : 1 ≤ (j:ℝ)+1 := by have H : 0 ≤ (j:ℝ) := Nat.cast_nonneg _; linarith
  have H := DR.id_linearPiExtended_top_of_frames b hb hf _ hp
  rw [← LinearRecovery.piLExtended_eq_linearPiExtended _ _ hp] at H
  exact H

omit [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] in
/-- Concrete actual Hilbert space ℓ₂, requiring no Dvoretzky--Rogers
hypothesis, once the common sup-norm graph package is available. -/
theorem exists_ck_to_realL2_smooth_all_failure
    (hpackages : FiberSupTestAvailable HilbertFailure.RealL2) :
    ∃ F : C(K,ℝ) → HilbertFailure.RealL2, ContDiff ℝ ∞ F ∧ LipschitzWith 1 F ∧ F 0 = 0 ∧
      IsCompact (closure (range F)) ∧ ∀ p : ℝ, 1 ≤ p → piLExtended F p = ⊤ := by
  apply exists_ck_smooth_all_failure_of_graphs hpackages
  intro j
  have hp : 1 ≤ (j:ℝ)+1 := by have H : 0 ≤ (j:ℝ) := Nat.cast_nonneg _; linarith
  have H := HilbertFailure.id_linearPiExtended_top _ hp
  rw [← LinearRecovery.piLExtended_eq_linearPiExtended _ _ hp] at H
  exact H

end
end FarmerJohnson.CK
#print axioms FarmerJohnson.CK.admissible_horizontal_dilation
#print axioms FarmerJohnson.CK.exists_ck_smooth_all_failure_of_graphs
#print axioms FarmerJohnson.CK.exists_ck_smooth_all_failure_of_frames
#print axioms FarmerJohnson.CK.exists_ck_to_realL2_smooth_all_failure
