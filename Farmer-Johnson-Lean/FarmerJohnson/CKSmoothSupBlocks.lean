import FarmerJohnson.CKSupTestingRecovery
import FarmerJohnson.SmoothTestPreservation
import FarmerJohnson.Dilation
import FarmerJohnson.ZZWeightedInterpolationRepeat
import Mathlib.Analysis.Convex.TotallyBounded

/-! From a strict sup-norm test violation, clip the domain to a compact
box, retain the violating finite test, and mollify within the compact
closed convex hull. Dilation then gives arbitrarily small smooth blocks. -/
open scoped BigOperators ContDiff ENNReal NNReal
open Set Metric
namespace FarmerJohnson.CK
open Summing Mollification
noncomputable section

def clipSupBox {n : ℕ} (R : ℝ) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i => min R (max (-R) (x i))

theorem clipSupBox_lipschitz (n : ℕ) (R : ℝ) :
    LipschitzWith 1 (clipSupBox (n := n) R) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [NNReal.coe_one,one_mul,dist_pi_le_iff dist_nonneg]
  intro i
  rw [Real.dist_eq]
  apply (WeightedInterpolation.min_const_abs_sub_le R _ _).trans
  apply (WeightedInterpolation.max_const_abs_sub_le (-R) _ _).trans
  rw [← Real.dist_eq]
  exact dist_le_pi_dist x y i

theorem clipSupBox_bound {n : ℕ} (R : ℝ) (hR : 0 ≤ R) (x : Fin n → ℝ) :
    clipSupBox R x ∈ closedBall (0 : Fin n → ℝ) R := by
  rw [mem_closedBall,dist_pi_le_iff hR]
  intro i
  change dist (min R (max (-R) (x i))) 0 ≤ R
  rw [Real.dist_eq,sub_zero,abs_le]
  exact ⟨le_min (by linarith) (le_max_left _ _),min_le_left _ _⟩

theorem clipSupBox_eq_self {n : ℕ} (R : ℝ) (x : Fin n → ℝ) (hx : ‖x‖ ≤ R) :
    clipSupBox R x = x := by
  funext i
  have hb : |x i| ≤ R := (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm x i : |x i| ≤ ‖x‖).trans hx
  change min R (max (-R) (x i)) = x i
  rw [max_eq_right (abs_le.mp hb).1,min_eq_right (abs_le.mp hb).2]

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [PseudoMetricSpace Y]

omit [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] in
theorem exists_clipped_violation {n : ℕ} (F : (Fin n → ℝ) → X) (T : X → Y)
    (p C : ℝ) (hbad : ¬ Admissible (T ∘ F) p C) :
    ∃ R : ℝ, 0 ≤ R ∧ ¬ Admissible (T ∘ F ∘ clipSupBox (n := n) R) p C := by
  unfold Admissible TestAdmissible at hbad
  push_neg at hbad
  obtain ⟨k,u,v,a,ha,hv⟩ := hbad
  let R : ℝ := max 1 ((∑ i, ‖u i‖)+(∑ i, ‖v i‖))
  have hR : 0 ≤ R := (by norm_num : (0:ℝ) ≤ 1).trans (le_max_left _ _)
  have hu (i : Fin k) : clipSupBox R (u i) = u i := by
    apply clipSupBox_eq_self
    calc
      _ ≤ ∑ j, ‖u j‖ := Finset.single_le_sum (fun j _ => norm_nonneg (u j)) (Finset.mem_univ i)
      _ ≤ _ := (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => norm_nonneg _)).trans (le_max_right _ _)
  have hv' (i : Fin k) : clipSupBox R (v i) = v i := by
    apply clipSupBox_eq_self
    calc
      _ ≤ ∑ j, ‖v j‖ := Finset.single_le_sum (fun j _ => norm_nonneg (v j)) (Finset.mem_univ i)
      _ ≤ _ := (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => norm_nonneg _)).trans (le_max_right _ _)
  refine ⟨R,hR,fun H => ?_⟩
  have H' := H k u v a ha
  unfold poweredNumerator at H' hv
  simp only [Function.comp_apply,hu,hv'] at H' hv
  exact (not_lt_of_ge H') hv

set_option maxHeartbeats 1000000 in
theorem exists_smooth_supBlock_of_lt (T : X → Y) (hT : Continuous T)
    (p C : ℝ) (hp : 1 ≤ p) (hC : 0 ≤ C) (hpackages : FiberSupTestAvailable X)
    (hlt : ENNReal.ofReal C < piLExtended T p) :
    ∃ n : ℕ, ∃ f : (Fin n → ℝ) → X, ContDiff ℝ ∞ f ∧ LipschitzWith 1 f ∧
      IsCompact (closure (range f)) ∧ ENNReal.ofReal C < piLExtended (T ∘ f) p := by
  have hp' : 0 < p := by linarith
  rw [finite_sup_norm_testing_of_graphs T p hp hpackages] at hlt
  obtain ⟨n,hn⟩ := lt_iSup_iff.mp hlt
  obtain ⟨F,hF⟩ := lt_iSup_iff.mp hn
  have hbad : ¬ Admissible (T ∘ F.val) p C := fun H =>
    (not_lt_of_ge ((piLExtended_le_iff_admissible _ p C hp' hC).mpr H)) hF
  obtain ⟨R,hR,hRbad⟩ := exists_clipped_violation F.val T p C hbad
  let g := F.val ∘ clipSupBox (n := n.val) R
  have hg : LipschitzWith 1 g := by
    simpa only [one_mul] using F.property.comp (clipSupBox_lipschitz n.val R)
  let A : Set X := F.val '' closedBall (0 : Fin n.val → ℝ) R
  let B : Set X := closure (convexHull ℝ A)
  have hA : IsCompact A := (isCompact_closedBall _ _).image F.property.continuous
  have hB : IsCompact B := isCompact_iff_totallyBounded_isComplete.mpr
    ⟨(totallyBounded_convexHull X hA.totallyBounded).closure, isClosed_closure.isComplete⟩
  have hBC : Convex ℝ B := (convex_convexHull ℝ A).closure
  have hmem (z : Fin n.val → ℝ) : g z ∈ B :=
    subset_closure (subset_convexHull ℝ A ⟨_,clipSupBox_bound R hR z,rfl⟩)
  obtain ⟨ε,hε,hkeep⟩ := exists_uniform_radius_preserving_failure g T hT p C hp' hRbad
  obtain ⟨f,hfd,hfL,hferr,hfm⟩ :=
    exists_convex_smooth_approximation g 1 hg B hBC hB.isClosed hmem ε hε
  refine ⟨n.val,f,hfd,hfL,hB.of_isClosed_subset isClosed_closure
    (closure_minimal (range_subset_iff.mpr hfm) hB.isClosed),?_⟩
  exact lt_of_not_ge (fun H => hkeep f hferr ((piLExtended_le_iff_admissible _ p C hp' hC).mp H))

theorem exists_small_smooth_supBlock (p C M : ℝ) (hp : 1 ≤ p) (hC : 0 ≤ C) (hM : 0 < M)
    (hpackages : FiberSupTestAvailable X) (hlt : ENNReal.ofReal C < piLExtended (id : X → X) p) :
    ∃ n : ℕ, ∃ f : (Fin n → ℝ) → X, ContDiff ℝ ∞ f ∧ LipschitzWith 1 f ∧
      (∀ z, ‖f z‖ ≤ M) ∧ IsCompact (closure (range f)) ∧ ENNReal.ofReal C < piLExtended f p := by
  obtain ⟨n,f,hfd,hfL,hfc,hfv⟩ := exists_smooth_supBlock_of_lt (id : X → X)
    continuous_id p C hp hC hpackages hlt
  obtain ⟨B,hB⟩ := (hfc.image continuous_norm).bddAbove
  have hBf (x : Fin n → ℝ) : ‖f x‖ ≤ max B 0 :=
    (hB ⟨f x,subset_closure ⟨x,rfl⟩,rfl⟩).trans (le_max_left _ _)
  let r := M/(1+max B 0)
  have hr : 0 < r := div_pos hM (by positivity)
  let F := dilate r f
  refine ⟨n,F,dilate_smooth r f hfd,dilate_lipschitz r hr f 1 hfL,?_,?_,?_⟩
  · intro x
    apply (dilate_bound r hr f (max B 0) hBf x).trans
    change (M/(1+max B 0))*max B 0 ≤ M
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    nlinarith
  · let K := (fun y : X => r • y) '' closure (range f)
    have hK : IsCompact K := hfc.image (continuous_const.smul continuous_id)
    apply hK.of_isClosed_subset isClosed_closure
    apply closure_minimal _ hK.isClosed
    rintro y ⟨x,rfl⟩
    exact ⟨f (r⁻¹ • x),subset_closure ⟨_,rfl⟩,rfl⟩
  · rw [piLExtended_dilate r hr _ p (by linarith)]
    exact hfv

end
end FarmerJohnson.CK
#print axioms FarmerJohnson.CK.clipSupBox_lipschitz
#print axioms FarmerJohnson.CK.clipSupBox_bound
#print axioms FarmerJohnson.CK.clipSupBox_eq_self
#print axioms FarmerJohnson.CK.exists_clipped_violation
#print axioms FarmerJohnson.CK.exists_smooth_supBlock_of_lt
#print axioms FarmerJohnson.CK.exists_small_smooth_supBlock
