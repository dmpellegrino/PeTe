import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic
open scoped BigOperators InnerProductSpace ComplexConjugate
open Module
noncomputable section
namespace QuditUnitary
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
variable {I J : Type} [Fintype I] {q h : ℕ}
set_option maxHeartbeats 500000

theorem completeAt (dim : finrank ℂ E = Fintype.card I) (j : J ↪ I)
    {v : J → E} (hv : Orthonormal ℂ v) :
    ∃ b : OrthonormalBasis I ℂ E, ∀ a, b (j a) = v a := by
  classical
  let f := Function.extend j v (fun _ => (0:E))
  let e := Equiv.ofInjective j j.injective
  have hf (a) : f (j a) = v a := j.injective.extend_apply _ _ a
  have eq : (Set.range j).restrict f = v ∘ e.symm := by
    funext x
    obtain ⟨a,rfl⟩ := e.surjective x
    rw [Function.comp_apply,Equiv.symm_apply_apply]
    exact hf a
  have ho : Orthonormal ℂ ((Set.range j).restrict f) := by
    rw [eq]
    exact hv.comp _ e.symm.injective
  obtain ⟨b,hb⟩ := ho.exists_orthonormalBasis_extension_of_card_eq dim
  exact ⟨b, fun a => (hb _ ⟨a,rfl⟩).trans (hf a)⟩

def avg (b : OrthonormalBasis (Option I) ℂ E) (g : Fin q × Fin h ↪ I) :
    Option (Fin q) → E
  | none => b none
  | some a => ((Real.sqrt h)⁻¹ : ℂ) • ∑ t : Fin h, b (some (g (a,t)))

omit [FiniteDimensional ℂ E] in
theorem avg_orthonormal (b : OrthonormalBasis (Option I) ℂ E) (g : Fin q × Fin h ↪ I)
    (hh : 0 < h) : Orthonormal ℂ (avg b g) := by
  classical
  rw [orthonormal_iff_ite]
  intro a c
  cases a <;> cases c <;>
    simp only [avg,inner_smul_left,inner_smul_right,sum_inner,inner_sum,
      orthonormal_iff_ite.mp b.orthonormal,Option.some.injEq,g.injective.eq_iff,Prod.mk.injEq,
      reduceCtorEq,if_false,if_true,Finset.sum_const_zero,mul_zero]
  rename_i a c
  by_cases hac : a = c
  · subst c
    have hp : (Real.sqrt h : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr (by positivity : (0:ℝ)<h)).ne'
    have hsq : (Real.sqrt h : ℂ)^2 = h := by exact_mod_cast Real.sq_sqrt (by positivity : (0:ℝ) ≤ h)
    simp
    field_simp
    <;> linear_combination -hsq
  · simp [hac]

theorem rotate (dim : finrank ℂ E = Fintype.card (Option I))
    (g : Fin q × Fin h ↪ I) (hh : 0 < h) {v : Option (Fin q) → E} (hv : Orthonormal ℂ v) :
    ∃ B : OrthonormalBasis (Option I) ℂ E, ∀ a, v a = avg B g a := by
  classical
  let j₀ : Fin q ↪ I := ⟨fun a => g (a,⟨0,hh⟩), fun _ _ e => congrArg Prod.fst (g.injective e)⟩
  let j : Option (Fin q) ↪ Option I := ⟨Option.map j₀,by
    rintro (_|x) (_|y) <;> simp [j₀.injective.eq_iff]⟩
  obtain ⟨b,hb⟩ := completeAt dim j hv
  obtain ⟨c,hc⟩ := completeAt dim j (avg_orthonormal b g hh)
  let L := c.repr.trans b.repr.symm
  have hl (a) : L (avg b g a) = v a := by
    rw [← hc a, ← hb a]
    apply b.repr.injective
    change b.repr (b.repr.symm (c.repr (c (j a)))) = _
    rw [LinearIsometryEquiv.apply_symm_apply,c.repr_self,b.repr_self]
  refine ⟨b.map L, fun a => ?_⟩
  have he := (hl a).symm
  cases a <;> simpa only [avg,map_smul,map_sum,OrthonormalBasis.map_apply] using he
#print axioms rotate
end QuditUnitary
