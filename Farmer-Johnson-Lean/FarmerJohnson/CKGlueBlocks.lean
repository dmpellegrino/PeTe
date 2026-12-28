import FarmerJohnson.CKSmoothGlue

/-! The specific smooth blocks from the C(K) gluing lemma. A scalar
cutoff at the distinguished evaluation multiplies the bounded
finite-dimensional smooth contraction on scaled evaluations. -/
open scoped BigOperators ContDiff
open Filter Topology
namespace FarmerJohnson.CK
noncomputable section

variable {K : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K]
variable {ι : Type*} [Fintype ι]
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

omit [T2Space K] in
theorem evaluation_norm_le (s : ι → K) (f : C(K,ℝ)) : ‖evaluation s f‖ ≤ ‖f‖ := by
  simpa only [map_zero, dist_zero_right, NNReal.coe_one, one_mul] using
    (evaluation_lipschitz s).dist_le_mul f 0

def evaluationCLM (s : ι → K) : C(K,ℝ) →L[ℝ] (ι → ℝ) :=
  (evaluation s).mkContinuous 1 (fun f => by simpa using evaluation_norm_le s f)

omit [T2Space K] in
theorem evaluation_smooth (s : ι → K) : ContDiff ℝ ∞ (evaluation s) :=
  (evaluationCLM s).contDiff

omit [T2Space K] [Fintype ι] in
theorem pointEvaluation_lipschitz (t : K) : LipschitzWith 1 (fun f : C(K,ℝ) => f t) := by
  apply LipschitzWith.of_dist_le_mul
  intro f g
  simpa only [NNReal.coe_one,one_mul] using ContinuousMap.dist_apply_le_dist (f := f) (g := g) t

omit [T2Space K] [Fintype ι] in
theorem pointEvaluation_smooth (t : K) : ContDiff ℝ ∞ (fun f : C(K,ℝ) => f t) :=
  (ContinuousMap.evalCLM ℝ (M := ℝ) t).contDiff

def scaledEvaluation (s : ι → K) (b : NNReal) (f : C(K,ℝ)) : ι → ℝ :=
  (b:ℝ)⁻¹ • evaluation s f

omit [T2Space K] in
theorem scaledEvaluation_lipschitz (s : ι → K) (b : NNReal) :
    LipschitzWith b⁻¹ (scaledEvaluation s b) := by
  apply LipschitzWith.of_dist_le_mul
  intro f g
  rw [dist_eq_norm, scaledEvaluation, scaledEvaluation, ← smul_sub, norm_smul,
    Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (b:ℝ)⁻¹), ← map_sub, NNReal.coe_inv]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [dist_eq_norm]
  exact evaluation_norm_le s (f-g)

omit [T2Space K] in
theorem scaledEvaluation_smooth (s : ι → K) (b : NNReal) :
    ContDiff ℝ ∞ (scaledEvaluation s b) :=
  (evaluation_smooth s).const_smul ((b:ℝ)⁻¹)

def ckBlock (s : ι → K) (t : K) (b : NNReal) (θ : ℝ → ℝ) (H : (ι → ℝ) → Y)
    (f : C(K,ℝ)) : Y := θ (f t) • H (scaledEvaluation s b f)

omit [T2Space K] in
theorem ckBlock_smooth (s : ι → K) (t : K) (b : NNReal) (θ : ℝ → ℝ) (H : (ι → ℝ) → Y)
    (hθ : ContDiff ℝ ∞ θ) (hH : ContDiff ℝ ∞ H) : ContDiff ℝ ∞ (ckBlock s t b θ H) :=
  (hθ.comp (pointEvaluation_smooth t)).smul (hH.comp (scaledEvaluation_smooth s b))

omit [T2Space K] in
theorem ckBlock_contraction (s : ι → K) (t : K) (b L : NNReal) (M : ℝ)
    (θ : ℝ → ℝ) (H : (ι → ℝ) → Y)
    (hθ : LipschitzWith L θ) (hH : LipschitzWith 1 H)
    (hunit : ∀ x, 0 ≤ θ x ∧ θ x ≤ 1) (hbound : ∀ z, ‖H z‖ ≤ M)
    (hbudget : (L:ℝ)*M+(b:ℝ)⁻¹ ≤ 1) : LipschitzWith 1 (ckBlock s t b θ H) := by
  have hL : LipschitzWith L (θ ∘ fun f : C(K,ℝ) => f t) := by
    simpa only [mul_one] using hθ.comp (pointEvaluation_lipschitz t)
  have hC : LipschitzWith b⁻¹ (H ∘ scaledEvaluation s b) := by
    simpa only [one_mul] using hH.comp (scaledEvaluation_lipschitz s b)
  refine cutoff_product_contraction _ _ L b⁻¹ M hL hC (fun f => hunit (f t))
    (fun f => hbound _) ?_
  simpa only [NNReal.coe_inv] using hbudget

omit [T2Space K] [Fintype ι] in
theorem ckBlock_tsupport_subset (s : ι → K) (t : K) (b : NNReal)
    (θ : ℝ → ℝ) (H : (ι → ℝ) → Y) :
    tsupport (ckBlock s t b θ H) ⊆ (fun f : C(K,ℝ) => f t) ⁻¹' tsupport θ := by
  change closure (Function.support (ckBlock s t b θ H)) ⊆ _
  apply closure_minimal
  · intro f hf
    apply subset_tsupport θ
    intro h
    exact (Function.mem_support.mp hf) (by simp [ckBlock,h])
  · exact (isClosed_tsupport θ).preimage (pointEvaluation_lipschitz t).continuous

end
end FarmerJohnson.CK
#print axioms FarmerJohnson.CK.evaluation_norm_le
#print axioms FarmerJohnson.CK.evaluation_smooth
#print axioms FarmerJohnson.CK.pointEvaluation_lipschitz
#print axioms FarmerJohnson.CK.pointEvaluation_smooth
#print axioms FarmerJohnson.CK.scaledEvaluation_lipschitz
#print axioms FarmerJohnson.CK.scaledEvaluation_smooth
#print axioms FarmerJohnson.CK.ckBlock_smooth
#print axioms FarmerJohnson.CK.ckBlock_contraction
#print axioms FarmerJohnson.CK.ckBlock_tsupport_subset
