import RosWeightedFiniteFourierComplex
import Mathlib.Topology.ContinuousMap.Weierstrass
open Finset
namespace RosWeighted
noncomputable section

variable {E F : Type} [AddCommMonoid F]

def finiteFourierHom (L : F → E → ℝ)
    (h0 : ∀ z, L 0 z = 0)
    (ha : ∀ s t z, L (s+t) z = L s z + L t z) :
    AddMonoidAlgebra ℂ F →ₐ[ℂ] (E → ℂ) :=
  AddMonoidAlgebra.lift ℂ F (E → ℂ)
    { toFun := fun t z => Complex.exp ((L (Multiplicative.toAdd t) z:ℂ)*Complex.I)
      map_one' := by funext z; simp [h0]
      map_mul' := by
        intro s t
        funext z
        change Complex.exp ((L (Multiplicative.toAdd s + Multiplicative.toAdd t) z:ℂ)*Complex.I) =
          Complex.exp ((L (Multiplicative.toAdd s) z:ℂ)*Complex.I) *
          Complex.exp ((L (Multiplicative.toAdd t) z:ℂ)*Complex.I)
        rw [ha,Complex.ofReal_add,add_mul,Complex.exp_add] }

theorem finiteFourierHom_apply (L : F → E → ℝ)
    (h0 : ∀ z, L 0 z = 0)
    (ha : ∀ s t z, L (s+t) z = L s z + L t z)
    (a : AddMonoidAlgebra ℂ F) (z : E) :
    finiteFourierHom L h0 ha a z =
      ∑ t ∈ a.support, a t * Complex.exp ((L t z:ℂ)*Complex.I) := by
  classical
  simp [finiteFourierHom,AddMonoidAlgebra.lift_apply,Finsupp.sum,Pi.smul_apply,smul_eq_mul]

theorem finiteFourier_char_mem (L : F → E → ℝ)
    (h0 : ∀ z, L 0 z = 0)
    (ha : ∀ s t z, L (s+t) z = L s z + L t z) (t : F) :
    (fun z => Complex.exp ((L t z:ℂ)*Complex.I)) ∈ (finiteFourierHom L h0 ha).range := by
  refine ⟨AddMonoidAlgebra.single t 1,?_⟩
  simp [finiteFourierHom,AddMonoidAlgebra.lift_single]

theorem finiteFourier_cos_mem {F : Type} [AddCommGroup F] (L : F → E → ℝ)
    (h0 : ∀ z, L 0 z = 0)
    (ha : ∀ s t z, L (s+t) z = L s z + L t z) (t : F) :
    (fun z => (Real.cos (L t z):ℂ)) ∈ (finiteFourierHom L h0 ha).range := by
  let S := (finiteFourierHom L h0 ha).range
  have h1 := finiteFourier_char_mem L h0 ha t
  have h2 := finiteFourier_char_mem L h0 ha (-t)
  have hn (z : E) : L (-t) z = -L t z := by
    have hh := ha t (-t) z
    rw [add_neg_cancel,h0] at hh
    linarith
  have hsum : (fun z => (Real.cos (L t z):ℂ)) =
      (1/2:ℂ) • ((fun z => Complex.exp ((L t z:ℂ)*Complex.I)) +
                 (fun z => Complex.exp ((L (-t) z:ℂ)*Complex.I))) := by
    funext z
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, hn, Complex.ofReal_neg, Complex.ofReal_cos]
    rw [← Complex.two_cos]
    ring
  rw [hsum]
  exact S.smul_mem (S.add_mem h1 h2) _

theorem finiteFourier_polynomial_mem {E : Type} (S : Subalgebra ℂ (E → ℂ)) (g : E → ℝ)
    (hg : (fun x => (g x:ℂ)) ∈ S) (p : Polynomial ℝ) :
    (fun x => ((p.eval (g x):ℝ):ℂ)) ∈ S := by
  have hform : (fun x => ((p.eval (g x):ℝ):ℂ)) =
      ∑ k ∈ p.support, (algebraMap ℂ (E → ℂ) (p.coeff k:ℂ)) * (fun x => (g x:ℂ)) ^ k := by
    funext x
    rw [Polynomial.eval_eq_sum]
    simp [Polynomial.sum,Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_pow,Finset.sum_apply]
  rw [hform]
  exact S.sum_mem (fun k _ => S.mul_mem (S.algebraMap_mem _) (S.pow_mem hg _))

#print axioms finiteFourierHom_apply
#print axioms finiteFourier_cos_mem
#print axioms finiteFourier_polynomial_mem
end
end RosWeighted
