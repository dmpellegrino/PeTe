/- Vacuum trace on the concrete product of reduced-word spaces. -/
import Qudit_V10_Lemma61_Stage2
open scoped BigOperators InnerProductSpace
namespace QuditWordTrace
open Classical QuditLemma61 QuditLemma61.Stage2
noncomputable section
variable {A ν : Type*}
def emptyWord : Word A := ⟨[], trivial⟩
def wordPerm : List A → (Word A ≃ Word A)
  | [] => Equiv.refl _
  | a::l => (wordPerm l).trans (wordSwap A a)
theorem wordPerm_push (a : A) (w : Word A) :
    wordPerm (wordSwap A a w).val = (wordPerm w.val).trans (wordSwap A a) := by
  apply Equiv.ext
  intro x
  rcases w with ⟨w, hw⟩
  change wordPerm (push A a w) x = wordSwap A a (wordPerm w x)
  cases w with
  | nil => rfl
  | cons b l =>
    by_cases h : a = b
    · subst b
      simp only [push, if_pos rfl, if_true, wordPerm, Equiv.trans_apply, wordSwap_invol]
    · simp only [push, if_neg h, wordPerm, Equiv.trans_apply]
theorem wordPerm_reduce (l : List A) :
    wordPerm (wordPerm l (emptyWord : Word A)).val = wordPerm l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change wordPerm (wordSwap A a (wordPerm l emptyWord)).val = (wordPerm l).trans (wordSwap A a)
    rw [wordPerm_push, ih]
theorem wordPerm_fix (l : List A) (h : wordPerm l (emptyWord : Word A) = emptyWord) :
    wordPerm l = Equiv.refl _ := by
  rw [← wordPerm_reduce l, h]
  rfl

def vac : ν → Word A := fun _ => emptyWord
def tensorPerm : List (ν → Option A) → ((ν → Word A) ≃ (ν → Word A))
  | [] => Equiv.refl _
  | a::l => (tensorPerm l).trans (tensorSwap a)
def atSite (l : List (ν → Option A)) (v : ν) : List A := l.filterMap (fun s => s v)
theorem tensorPerm_apply (l : List (ν → Option A)) (w : ν → Word A) (v : ν) :
    tensorPerm l w v = wordPerm (atSite l v) (w v) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change localSwap (a v) (tensorPerm l w v) = wordPerm (atSite (a::l) v) (w v)
    rw [ih]
    unfold atSite
    rw [List.filterMap_cons]
    cases h : a v <;> simp [h, localSwap, wordPerm]

theorem tensorPerm_fix (l : List (ν → Option A)) (h : tensorPerm l (vac : ν → Word A) = vac) :
    tensorPerm l = Equiv.refl _ := by
  ext w v
  rw [tensorPerm_apply]
  have hv := congrFun h v
  rw [tensorPerm_apply] at hv
  change wordPerm (atSite l v) emptyWord = emptyWord at hv
  rw [wordPerm_fix _ hv]
  rfl

theorem tensorPerm_append (l m : List (ν → Option A)) :
    tensorPerm (l++m) = (tensorPerm m).trans (tensorPerm l) := by
  induction l with
  | nil => ext w v; rfl
  | cons a l ih =>
    simp only [List.cons_append, tensorPerm, ih]
    ext w v
    rfl

theorem tensorPerm_fix_cyclic (l m : List (ν → Option A)) :
    tensorPerm (l++m) (vac : ν → Word A) = vac ↔ tensorPerm (m++l) vac = vac := by
  constructor
  · intro h
    have hId := tensorPerm_fix _ h
    rw [tensorPerm_append] at hId ⊢
    apply (tensorPerm l).injective
    change tensorPerm l (tensorPerm m (tensorPerm l vac)) = tensorPerm l vac
    have he := Equiv.congr_fun hId (tensorPerm l vac)
    exact he
  · intro h
    have hId := tensorPerm_fix _ h
    rw [tensorPerm_append] at hId ⊢
    apply (tensorPerm m).injective
    change tensorPerm m (tensorPerm l (tensorPerm m vac)) = tensorPerm m vac
    have he := Equiv.congr_fun hId (tensorPerm m vac)
    exact he
local notation "F" => lp (fun _ : ν → Word A => ℂ) 2
def opProduct : List (ν → Option A) → (F →L[ℂ] F)
  | [] => 1
  | a::l => (tensorOperator a).comp (opProduct l)
theorem opProduct_e (l : List (ν → Option A)) (w : ν → Word A) :
    opProduct l (e w) = e (tensorPerm l w) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [opProduct, ContinuousLinearMap.comp_apply, ih, tensorOperator_e, tensorPerm, Equiv.trans_apply]
theorem opProduct_append (l m : List (ν → Option A)) :
    opProduct (l++m) = (opProduct l).comp (opProduct m) := by
  apply clm_ext_e
  intro w
  rw [ContinuousLinearMap.comp_apply, opProduct_e, opProduct_e, opProduct_e, tensorPerm_append]
  rfl
def vacuumState (T : F →L[ℂ] F) : ℂ := ⟪e (vac : ν → Word A), T (e vac)⟫_ℂ
theorem vacuumState_product (l : List (ν → Option A)) :
    vacuumState (opProduct l) = if tensorPerm l (vac : ν → Word A) = vac then 1 else 0 := by
  unfold vacuumState
  rw [opProduct_e, e_inner]
  by_cases h : tensorPerm l (vac : ν → Word A) = vac
  · simp [h]
  · simp [h, Ne.symm h]
theorem vacuumState_cyclic_products (l m : List (ν → Option A)) :
    vacuumState ((opProduct l).comp (opProduct m)) =
      vacuumState ((opProduct m).comp (opProduct l)) := by
  rw [← opProduct_append, ← opProduct_append, vacuumState_product, vacuumState_product]
  rw [tensorPerm_fix_cyclic]
end
end QuditWordTrace
#print axioms QuditWordTrace.wordPerm_fix
#print axioms QuditWordTrace.tensorPerm_fix
#print axioms QuditWordTrace.vacuumState_product
#print axioms QuditWordTrace.vacuumState_cyclic_products
namespace QuditWordTrace
noncomputable section
open Classical QuditLemma61 QuditLemma61.Stage2
variable {A ν : Type*}
local notation "F" => lp (fun _ : ν → Word A => ℂ) 2
def vacuumLinear : (F →L[ℂ] F) →ₗ[ℂ] ℂ where
  toFun := vacuumState
  map_add' T S := by simp [vacuumState, inner_add_right]
  map_smul' c T := by simp [vacuumState, inner_smul_right]

theorem vacuumLinear_cyclic_products (l m : List (ν → Option A)) :
    (vacuumLinear : (F →L[ℂ] F) →ₗ[ℂ] ℂ) (opProduct l * opProduct m) =
      vacuumLinear (opProduct m * opProduct l) :=
  vacuumState_cyclic_products l m

def wordPolynomial {I : Type*} (t : Finset I) (c : I → ℂ) (w : I → List (ν → Option A)) :
    F →L[ℂ] F := ∑ i ∈ t, c i • opProduct (w i)

theorem vacuumLinear_cyclic_polynomials {I J : Type*} (t : Finset I) (s : Finset J)
    (c : I → ℂ) (d : J → ℂ) (w : I → List (ν → Option A)) (z : J → List (ν → Option A)) :
    vacuumLinear (wordPolynomial t c w * wordPolynomial s d z) =
      vacuumLinear (wordPolynomial s d z * wordPolynomial t c w) := by
  simp only [wordPolynomial, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
    map_sum, map_smul, smul_eq_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  rw [vacuumLinear_cyclic_products]
  ring

end
end QuditWordTrace
#print axioms QuditWordTrace.vacuumLinear_cyclic_polynomials
