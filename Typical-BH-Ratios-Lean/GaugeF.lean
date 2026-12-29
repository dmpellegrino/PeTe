import FormF
import MaximumC
namespace TypicalBH
open Torus Finset
noncomputable section
variable {m d : ℕ}
abbrev CoordF (m d : ℕ) := Fin m × Fin d

def gaugeF (y : CoordF m d → Circle) : T (m*(d+1)) := fun k =>
  let p : Fin m × Fin (d+1) := finProdFinEquiv.symm k
  Fin.cons (α := fun _ => Circle) 1 (fun j => y (p.1,j)) p.2

theorem gaugeNormF (a : ↥(supportF m (d+1)) → ℂ) (z : T (m*(d+1))) :
    ∃ y : CoordF m d → Circle,
      ‖poly _ a z‖ = ‖poly _ a (gaugeF y)‖ := by
  let c : Fin m → Circle := fun i => z (finProdFinEquiv (i,(0 : Fin (d+1))))
  let y : CoordF m d → Circle := fun p => z (finProdFinEquiv (p.1,p.2.succ)) / c p.1
  have h (i : Fin m) (j : Fin (d+1)) :
      (z (finProdFinEquiv (i,j)) : ℂ) =
      (gaugeF y (finProdFinEquiv (i,j)) : ℂ) * (c i : ℂ) := by
    rw [← Circle.coe_mul]
    congr 1
    cases j using Fin.cases with
    | zero => simp [gaugeF,c]; rfl
    | succ j => simp [gaugeF,y]; rfl
  have eq : poly _ a z = poly _ a (gaugeF y) * ∏ i, (c i : ℂ) := by
    unfold poly
    rw [sum_mul]
    apply sum_congr rfl
    intro b _
    obtain ⟨s,rfl⟩ := (equivF m (d+1)).surjective b
    rw [equivF_val,monomialF s (fun j => (z j : ℂ)),monomialF s (fun j => (gaugeF y j : ℂ))]
    simp_rw [h,prod_mul_distrib,mul_assoc]
  have hc : ‖∏ i, (c i : ℂ)‖ = 1 := by
    rw [norm_prod]
    exact prod_eq_one (fun i _ => Circle.norm_coe (c i))
  exact ⟨y,by rw [eq,norm_mul,hc,mul_one]⟩
#print axioms gaugeNormF
end
end TypicalBH
