import FarmerJohnson.FiniteBidual
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Tactic

/-! Real pointed Lipschitz functions, represented isometrically by their
bounded normalized difference quotients. This gives the genuine Lipschitz
norm without presupposing a library definition of Lip₀. -/
open scoped ENNReal NNReal
namespace FarmerJohnson.LipZero
open NormedSpace
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 1000000
noncomputable section
variable (Y : Type*) [NormedAddCommGroup Y]

def quotient (f : Y → ℝ) (p : Y × Y) : ℝ :=
  (f p.1-f p.2)/dist p.1 p.2

abbrev DifferenceSpace : Type _ := lp (fun _ : Y × Y => ℝ) ∞

def lipZeroSubmodule : Submodule ℝ (DifferenceSpace Y) where
  carrier := {u | ∃ f : Y → ℝ, f 0 = 0 ∧ ∀ p, u p = quotient Y f p}
  zero_mem' := ⟨0,rfl,fun p => by simp [quotient]⟩
  add_mem' := by
    rintro u v ⟨f,hf,he⟩ ⟨g,hg,hge⟩
    refine ⟨f+g,by simp [hf,hg],fun p => ?_⟩
    change u p+v p = quotient Y (f+g) p
    rw [he,hge]
    simp [quotient,← add_div]
    ring
  smul_mem' := by
    rintro c u ⟨f,hf,he⟩
    refine ⟨c • f,by simp [hf],fun p => ?_⟩
    change c*u p = quotient Y (c • f) p
    rw [he]
    simp [quotient,mul_sub,mul_div_assoc]
    ring

abbrev Lip0Space : Type _ := lipZeroSubmodule Y

instance lipZeroNormedSpace : NormedSpace ℝ (Lip0Space Y) :=
  Submodule.normedSpace (𝕜:=ℝ) (lipZeroSubmodule Y)

def value (u : Lip0Space Y) (x : Y) : ℝ :=
  dist x 0 * u.val (x,0)

theorem value_of_repr (u : Lip0Space Y) (f : Y → ℝ) (hf : f 0 = 0)
    (he : ∀ p, u.val p = quotient Y f p) (x : Y) : value Y u x = f x := by
  unfold value
  rw [he]
  change dist x 0 * ((f x-f 0)/dist x 0) = f x
  rw [hf,sub_zero]
  by_cases hx : x=0
  · simp [hx,hf]
  · field_simp [dist_ne_zero.mpr hx]

theorem value_zero (u : Lip0Space Y) : value Y u 0 = 0 := by simp [value]

theorem value_quotient (u : Lip0Space Y) (x y : Y) :
    value Y u x-value Y u y = dist x y*u.val (x,y) := by
  obtain ⟨f,hf,he⟩ := u.property
  rw [value_of_repr Y u f hf he, value_of_repr Y u f hf he,he]
  change f x-f y = dist x y*((f x-f y)/dist x y)
  by_cases h : x=y
  · subst y; simp
  · field_simp [dist_ne_zero.mpr h]

theorem value_diff_bound (u : Lip0Space Y) (x y : Y) :
    |value Y u x-value Y u y| ≤ ‖u‖ * dist x y := by
  rw [value_quotient,abs_mul,abs_of_nonneg dist_nonneg,mul_comm]
  exact mul_le_mul_of_nonneg_right
    (lp.norm_apply_le_norm ENNReal.top_ne_zero u.val (x,y)) dist_nonneg

theorem value_lipschitz (u : Lip0Space Y) :
    LipschitzWith ‖u‖₊ (value Y u) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq]
  exact value_diff_bound Y u x y

theorem quotient_bound_of_lipschitz (f : Y → ℝ) (K : ℝ≥0)
    (hf : LipschitzWith K f) (p : Y × Y) : ‖quotient Y f p‖ ≤ K := by
  rw [Real.norm_eq_abs,quotient,abs_div,abs_of_nonneg dist_nonneg]
  by_cases h : p.1=p.2
  · simp [h]
  · apply (div_le_iff₀ (dist_pos.mpr h)).mpr
    simpa only [Real.dist_eq] using hf.dist_le_mul p.1 p.2

def ofLipschitz (f : Y → ℝ) (K : ℝ≥0) (hf : LipschitzWith K f) (h0 : f 0=0) :
    Lip0Space Y :=
  ⟨⟨quotient Y f,memℓp_infty_iff.mpr ⟨K,by
    rintro _ ⟨p,rfl⟩; exact quotient_bound_of_lipschitz Y f K hf p⟩⟩,f,h0,fun _ => rfl⟩

theorem ofLipschitz_eval (f : Y → ℝ) (K : ℝ≥0) (hf : LipschitzWith K f)
    (h0 : f 0=0) (x : Y) : value Y (ofLipschitz Y f K hf h0) x = f x :=
  value_of_repr Y _ f h0 (fun _ => rfl) x

theorem ofLipschitz_norm_le (f : Y → ℝ) (K : ℝ≥0) (hf : LipschitzWith K f) (h0 : f 0=0) :
    ‖ofLipschitz Y f K hf h0‖ ≤ K := by
  change ‖(ofLipschitz Y f K hf h0).val‖ ≤ K
  apply lp.norm_le_of_forall_le K.coe_nonneg
  intro p
  exact quotient_bound_of_lipschitz Y f K hf p

def evalLinear (x : Y) : Lip0Space Y →ₗ[ℝ] ℝ where
  toFun u := value Y u x
  map_add' u v := by
    change dist x 0*(u.val (x,0)+v.val (x,0)) =
      dist x 0*u.val (x,0)+dist x 0*v.val (x,0)
    ring
  map_smul' c u := by
    change dist x 0*(c*u.val (x,0)) = c*(dist x 0*u.val (x,0))
    ring

def evaluation (x : Y) : Dual ℝ (Lip0Space Y) :=
  (evalLinear Y x).mkContinuous ‖x‖ (fun u => by
    change ‖value Y u x‖ ≤ ‖x‖ * ‖u‖
    have h := value_diff_bound Y u x 0
    rw [value_zero,sub_zero,dist_zero_right,mul_comm] at h
    simpa only [Real.norm_eq_abs] using h)

theorem evaluation_apply (x : Y) (u : Lip0Space Y) :
    evaluation Y x u = value Y u x := rfl

theorem evaluation_lipschitz : LipschitzWith 1 (evaluation Y) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [NNReal.coe_one,one_mul,dist_eq_norm]
  apply ContinuousLinearMap.opNorm_le_bound _ dist_nonneg
  intro u
  change ‖value Y u x-value Y u y‖ ≤ dist x y*‖u‖
  rw [Real.norm_eq_abs,mul_comm]
  exact value_diff_bound Y u x y

end
end FarmerJohnson.LipZero
#print axioms FarmerJohnson.LipZero.value_of_repr
#print axioms FarmerJohnson.LipZero.value_zero
#print axioms FarmerJohnson.LipZero.value_quotient
#print axioms FarmerJohnson.LipZero.value_diff_bound
#print axioms FarmerJohnson.LipZero.value_lipschitz
#print axioms FarmerJohnson.LipZero.quotient_bound_of_lipschitz
#print axioms FarmerJohnson.LipZero.ofLipschitz_eval
#print axioms FarmerJohnson.LipZero.ofLipschitz_norm_le
#print axioms FarmerJohnson.LipZero.evaluation_apply
#print axioms FarmerJohnson.LipZero.evaluation_lipschitz
