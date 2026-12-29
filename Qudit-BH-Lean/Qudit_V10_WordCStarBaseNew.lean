import Qudit_V10_WordCStarSpan
import Qudit_V10_WordTraceMonotone
open scoped BigOperators InnerProductSpace InnerProduct
open Set
namespace QuditWordCStar
open Classical QuditWordTrace QuditLemma61 QuditLemma61.Stage2 QuditLemma51Stage2 QuditVacuumClosure
noncomputable section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 100000
variable {ν A : Type*}
local notation "F" => lp (fun _ : ν → Word A => ℂ) 2
local notation "B" => (F →L[ℂ] F)
instance (priority := 2000) algOrder : PartialOrder (algebra ν A) := CStarAlgebra.spectralOrder _
instance (priority := 2000) algPreorder : Preorder (algebra ν A) := algOrder.toPreorder
instance (priority := 2000) algLE : LE (algebra ν A) := algPreorder.toLE
instance (priority := 2000) algStarOrder : StarOrderedRing (algebra ν A) := CStarAlgebra.spectralOrderedRing _

theorem word_mem_algebra {X : B} (h : X ∈ wordSpan ν A) : X ∈ algebra ν A :=
  (wordAlg ν A).le_topologicalClosure h

def liftTensor (s : ν → Option A) : algebra ν A :=
  ⟨tensorOperator s, word_mem_algebra (tensor_mem s)⟩

@[simp] theorem coe_liftTensor (s : ν → Option A) : (liftTensor s : B) = tensorOperator s := rfl

theorem liftTensor_selfAdjoint (s : ν → Option A) : IsSelfAdjoint (liftTensor s) := by
  apply Subtype.ext
  exact tensor_star s

theorem wordSpan_cyclic {X Y : B} (hx : X ∈ wordSpan ν A) (hy : Y ∈ wordSpan ν A) :
    vacuumLinear (X*Y) = vacuumLinear (Y*X) := by
  unfold wordSpan at hx hy
  induction hx,hy using Submodule.span_induction₂ with
  | mem_mem x y h1 h2 =>
    obtain ⟨w,rfl⟩ := h1
    obtain ⟨z,rfl⟩ := h2
    exact vacuumLinear_cyclic_products w z
  | zero_left => simp
  | zero_right => simp
  | add_left x y z _ _ _ hx hy => simp only [add_mul,mul_add,map_add,hx,hy]
  | add_right x y z _ _ _ hx hy => simp only [add_mul,mul_add,map_add,hx,hy]
  | smul_left r x y _ _ h => simp only [smul_mul_assoc,mul_smul_comm,map_smul,h]
  | smul_right r x y _ _ h => simp only [smul_mul_assoc,mul_smul_comm,map_smul,h]

theorem cyclic_algebra (X Y : algebra ν A) :
    vacuumState ((X : B)*(Y : B)) = vacuumState ((Y : B)*(X : B)) := by
  let S := (wordSpan ν A : Set B)
  have hx : (X : B) ∈ closure S := X.property
  have hy : (Y : B) ∈ closure S := Y.property
  change vacuumContinuous ((X : B)*(Y : B)) = vacuumContinuous ((Y : B)*(X : B))
  have hs (P : B) (hP : P ∈ S) :
      ∀ Z ∈ closure S, vacuumContinuous (P*Z) = vacuumContinuous (Z*P) := by
    intro Z hZ
    have hc : IsClosed {Z : B | vacuumContinuous (P*Z) = vacuumContinuous (Z*P)} :=
      isClosed_eq (by fun_prop) (by fun_prop)
    exact closure_minimal (fun _ hz => wordSpan_cyclic hP hz) hc hZ
  have hc : IsClosed {Z : B | vacuumContinuous (Z*(Y : B)) = vacuumContinuous ((Y : B)*Z)} :=
    isClosed_eq (by fun_prop) (by fun_prop)
  exact closure_minimal (fun P hP => hs P hP _ hy) hc hx

def trLinear : algebra ν A →ₗ[ℝ] ℝ where
  toFun X := (vacuumState (X : B)).re
  map_add' X Y := by simp [vacuumState,inner_add_right]
  map_smul' c X := by simp [vacuumState,inner_smul_right_eq_smul,Complex.smul_re]

theorem trLinear_star_mul (T : algebra ν A) :
    trLinear (star T*T) = ‖(T : B) (e (vac : ν → Word A))‖^2 := by
  exact vacuum_star_mul (T : B)

theorem trLinear_monotone : Monotone (trLinear : algebra ν A →ₗ[ℝ] ℝ) :=
  monotone_of_star_mul_nonneg trLinear (fun T =>
    (trLinear_star_mul T).symm ▸ sq_nonneg _)

def trace : RealTrace (algebra ν A) where
  toLinearMap := trLinear
  monotone' := trLinear_monotone
  normalized := by change (vacuumState (1:B)).re = 1; rw [vacuum_normalized]; rfl
  cyclic X Y := congrArg Complex.re (cyclic_algebra X Y)
  star_invariant X := by
    change (vacuumState ((X : B)†)).re = (vacuumState (X : B)).re
    unfold vacuumState
    rw [ContinuousLinearMap.adjoint_inner_right]
    have h := inner_conj_symm (𝕜 := ℂ) ((X : B) (e vac)) (e (vac : ν → Word A))
    simpa only [Complex.star_def,Complex.conj_re] using (congrArg Complex.re h).symm

#print axioms trace
end
end QuditWordCStar
