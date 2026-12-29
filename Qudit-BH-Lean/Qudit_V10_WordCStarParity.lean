import Qudit_V10_WordCStarSpan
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
def parity (J : Finset ν) (T : B) : B :=
  conjugate (phaseFactor J) (phaseFactor_sign J) T

theorem parity_invol (J : Finset ν) (T : B) : parity J (parity J T) = T :=
  conjugate_invol _ _ _

theorem parity_add (J : Finset ν) (X Y : B) :
    parity J (X+Y) = parity J X + parity J Y := by
  simp [parity,conjugate,ContinuousLinearMap.add_comp,ContinuousLinearMap.comp_add]

theorem parity_smul (J : Finset ν) (c : ℂ) (T : B) :
    parity J (c • T) = c • parity J T := conjugate_smul _ _ _ _

theorem parity_zero (J : Finset ν) : parity J (0:B) = 0 := by simp [parity,conjugate]

theorem parity_mul (J : Finset ν) (X Y : B) :
    parity J (X*Y) = parity J X * parity J Y := by
  apply ContinuousLinearMap.ext
  intro x
  let D : B := phaseOp (phaseFactor J) (phaseFactor_sign J)
  change D (X (Y (D x))) = D (X (D (D (Y (D x)))))
  have h (z : F) : D (D z) = z := DFunLike.congr_fun (phaseOp_invol _ _) z
  rw [h]

theorem parity_one (J : Finset ν) : parity J (1:B) = 1 := by
  let D : B := phaseOp (phaseFactor J) (phaseFactor_sign J)
  change D * (1 * D) = 1
  rw [one_mul]
  exact phaseOp_invol _ _

theorem parity_star (J : Finset ν) (T : B) :
    parity J (star T) = star (parity J T) := by
  let D : B := phaseOp (phaseFactor J) (phaseFactor_sign J)
  change D * (star T * D) = star (D * (T * D))
  rw [star_mul,star_mul]
  have h : star D = D := phaseOp_self_adjoint _ _
  rw [h]
  noncomm_ring

theorem parity_product_mem (J : Finset ν) (w : List (ν → Option A)) :
    parity J (opProduct w) ∈ wordSpan ν A := by
  induction w with
  | nil => rw [opProduct, parity_one]; exact product_mem []
  | cons s w ih =>
    change parity J (tensorOperator s * opProduct w) ∈ wordSpan ν A
    rw [parity_mul]
    apply wordSpan_mul _ ih
    rw [parity,tensor_sign_conjugation]
    exact Submodule.smul_mem _ _ (tensor_mem s)

theorem parity_span_mem (J : Finset ν) {T : B} (h : T ∈ wordSpan ν A) :
    parity J T ∈ wordSpan ν A := by
  unfold wordSpan at h
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w,rfl⟩ := hx
    exact parity_product_mem J w
  | zero => rw [parity_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [parity_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [parity_smul]; exact Submodule.smul_mem _ _ hx

def parityLinear (J : Finset ν) : B →L[ℂ] B :=
  ({toFun := parity J, map_add' := parity_add J, map_smul' := parity_smul J} : B →ₗ[ℂ] B).mkContinuous
    1 (fun x => by simpa only [one_mul] using conjugate_norm_le (phaseFactor J) (phaseFactor_sign J) x)

theorem parity_algebra_mem (J : Finset ν) {T : B} (h : T ∈ algebra ν A) :
    parity J T ∈ algebra ν A := by
  change parity J T ∈ closure (wordSpan ν A : Set B)
  exact map_mem_closure (parityLinear J).continuous h (fun _ hx => parity_span_mem J hx)

def theta (J : Finset ν) : algebra ν A ≃⋆ₐ[ℝ] algebra ν A where
  toFun T := ⟨parity J (T : B), parity_algebra_mem J T.property⟩
  invFun T := ⟨parity J (T : B), parity_algebra_mem J T.property⟩
  left_inv T := Subtype.ext (parity_invol J (T : B))
  right_inv T := Subtype.ext (parity_invol J (T : B))
  map_add' X Y := Subtype.ext (parity_add J (X : B) (Y : B))
  map_mul' X Y := Subtype.ext (parity_mul J (X : B) (Y : B))
  map_star' X := Subtype.ext (parity_star J (X : B))
  map_smul' r X := Subtype.ext (parity_smul J (r:ℂ) (X : B))

@[simp] theorem theta_coe (J : Finset ν) (X : algebra ν A) :
    (theta (A := A) J X : B) = parity J (X : B) := by
  change parity J (X : B) = parity J (X : B)
  rfl

theorem theta_invol (J : Finset ν) : Function.Involutive (theta (A := A) J : algebra ν A → algebra ν A) := by
  intro X
  apply Subtype.ext
  change parity J (parity J (X : B)) = (X : B)
  exact parity_invol J (X : B)

theorem parity_vacuum (J : Finset ν) (T : B) : vacuumState (parity J T) = vacuumState T := by
  let D : B := phaseOp (phaseFactor J) (phaseFactor_sign J)
  have hv : D (e (vac : ν → Word A)) = e vac := by
    dsimp [D]
    rw [phaseOp_e]
    simp [phaseFactor,vac,emptyWord]
  change ⟪e vac, D (T (D (e vac)))⟫_ℂ = _
  rw [hv, ← ContinuousLinearMap.adjoint_inner_left, phaseOp_self_adjoint, hv]
  rfl

#print axioms theta
end
end QuditWordCStar
