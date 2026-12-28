import FarmerJohnson.SmoothL1Blocks
import FarmerJohnson.L1SmoothGlue
import FarmerJohnson.Dilation
import FarmerJohnson.ExponentMonotonicity

/-! Simultaneous smooth compact-range failure on real ℓ₁, obtained
from the nonsumming linear operator's finite blocks. The only
Banach-space-specific input is nonsummability of the linear operator. -/
noncomputable section
open scoped ContDiff NNReal ENNReal
open Set Filter Topology
namespace FarmerJohnson.Mollification
open Summing LinearRecovery L1Smooth

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem exists_small_smooth_L1Block (U : X →L[ℝ] Y) (p C M : ℝ)
    (hp : 1 ≤ p) (hC : 0 ≤ C) (hM : 0 < M)
    (hlt : ENNReal.ofReal C < linearPiExtended U p) :
    ∃ n : ℕ, ∃ f : Vec n → X, ContDiff ℝ ∞ f ∧ LipschitzWith 1 f ∧
      (∀ x, ‖f x‖ ≤ M) ∧ IsCompact (closure (range f)) ∧
      ENNReal.ofReal C < piLExtended (U ∘ f) p := by
  obtain ⟨n,f,hfd,hfL,_,hfc,hfval⟩ := exists_smooth_L1Block_of_lt_linearPi U p C hp hC hlt
  obtain ⟨B,hB⟩ := (hfc.image continuous_norm).bddAbove
  have hBf (x : Vec n) : ‖f x‖ ≤ max B 0 :=
    (hB ⟨f x,subset_closure ⟨x,rfl⟩,rfl⟩).trans (le_max_left _ _)
  let r := M / (1+max B 0)
  have hr : 0 < r := div_pos hM (by positivity)
  let F := dilate r f
  refine ⟨n,F,dilate_smooth r f hfd,dilate_lipschitz r hr f 1 hfL,?_,?_,?_⟩
  · intro x
    apply (dilate_bound r hr f (max B 0) hBf x).trans
    change (M / (1+max B 0))*max B 0 ≤ M
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    nlinarith
  · let K := (fun y : X => r • y) '' closure (range f)
    have hK : IsCompact K := hfc.image (continuous_const.smul continuous_id)
    apply hK.of_isClosed_subset isClosed_closure
    apply closure_minimal _ hK.isClosed
    rintro y ⟨x,rfl⟩
    exact ⟨f (r⁻¹ • x),subset_closure ⟨_,rfl⟩,rfl⟩
  · have hcomm : (U ∘ F) = dilate r (U ∘ f) := by
      funext x
      simp [F,dilate]
    rw [hcomm,piLExtended_dilate r hr _ p (lt_of_lt_of_le zero_lt_one hp)]
    exact hfval

/-- A single smooth compact-range contraction on actual scalar ℓ₁ has
infinite summing norm for every finite p ≥ 1 under nonsummability of
the supplied linear operator at all integer exponents. -/
theorem exists_smooth_compact_realL1_all_exponents_failure (U : X →L[ℝ] Y)
    (htop : ∀ j : ℕ, linearPiExtended U ((j:ℝ)+1) = ⊤) :
    ∃ F : RealL1 → X, ContDiff ℝ ∞ F ∧ LipschitzWith 1 F ∧
      IsCompact (closure (range F)) ∧ ∀ p : ℝ, 1 ≤ p → piLExtended (U ∘ F) p = ⊤ := by
  classical
  let M (j : ℕ) : ℝ := ((j:ℝ)+1)⁻¹
  have hM (j : ℕ) : 0 < M j := by dsimp [M]; positivity
  have hlim : Tendsto M atTop (𝓝 0) := by
    exact tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  have hblk (j : ℕ) : ∃ n : ℕ, ∃ f : Vec n → X, ContDiff ℝ ∞ f ∧
      LipschitzWith 1 f ∧ (∀ x, ‖f x‖ ≤ M j) ∧ IsCompact (closure (range f)) ∧
      ENNReal.ofReal ((j:ℝ)+1) < piLExtended (U ∘ f) ((j:ℝ)+1) :=
    exists_small_smooth_L1Block U _ _ _ (by have h : 0 ≤ (j:ℝ) := Nat.cast_nonneg _; linarith) (by positivity) (hM j)
      (by rw [htop j]; exact ENNReal.ofReal_lt_top)
  choose n H hHd hHL hHb hHc hHv using hblk
  obtain ⟨F,hFd,hFL,hFc,c,hchart⟩ :=
    exists_smooth_compact_glue n H M (fun j => (hM j).le) hlim hHd hHL hHc hHb
  refine ⟨F,hFd,hFL,hFc,?_⟩
  intro p hp
  by_contra hneq
  let P := piLExtended (U ∘ F) p
  have hP : ENNReal.ofReal P.toReal = P := ENNReal.ofReal_toReal hneq
  obtain ⟨j,hj⟩ := exists_nat_gt (max p P.toReal)
  have hpj : p ≤ (j:ℝ)+1 := by linarith [le_max_left p P.toReal]
  have hCj : P.toReal < (j:ℝ)+1 := by linarith [le_max_right p P.toReal]
  have hblock : piLExtended (U ∘ H j) ((j:ℝ)+1) ≤
      piLExtended (U ∘ F) ((j:ℝ)+1) := by
    have h := piLExtended_precompose (U ∘ F) (chart (n j) (c j))
      (chart_lipschitz (n j) (c j)) ((j:ℝ)+1) (by positivity)
    have heq : (U ∘ F) ∘ chart (n j) (c j) = U ∘ H j := by
      funext x
      simp only [Function.comp_apply,hchart]
    rwa [heq] at h
  have hm := piLExtended_exponent_mono (U ∘ F) p ((j:ℝ)+1) (lt_of_lt_of_le zero_lt_one hp) hpj
  have Hbad : ENNReal.ofReal ((j:ℝ)+1) ≤ P := (hHv j).le.trans (hblock.trans hm)
  rw [← hP] at Hbad
  exact (not_lt_of_ge ((ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp Hbad)) hCj

#print axioms FarmerJohnson.Mollification.exists_small_smooth_L1Block
#print axioms FarmerJohnson.Mollification.exists_smooth_compact_realL1_all_exponents_failure
end FarmerJohnson.Mollification
