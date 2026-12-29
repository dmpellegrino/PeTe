import SupportF

namespace TypicalBH
open Torus Finset

theorem supF {m n : ℕ} (a : ↥(supportF m n) → ℂ) :
    supDisc (supportF m n) a =
      ⨆ x : Fin m → Fin n → Disc, ‖∑ s : Fin m → Fin n,
        a (equivF m n s) * ∏ i, (x i (s i) : ℂ)‖ := by
  let e : (Fin (m*n) → Disc) ≃ (Fin m → Fin n → Disc) :=
    { toFun := fun x i j => x (finProdFinEquiv (i,j))
      invFun := fun x k => x (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
      left_inv := by intro x; funext k; exact congrArg x (finProdFinEquiv.apply_symm_apply k)
      right_inv := by intro x; funext i j; simp }
  unfold supDisc
  rw [← Equiv.iSup_comp e]
  apply iSup_congr
  intro x
  unfold discPoly
  rw [← Equiv.sum_comp (equivF m n)]
  congr 1
  apply sum_congr rfl
  intro s _
  rw [equivF_val, monomialF s (fun k => (x k : ℂ))]
  rfl

#print axioms supF
end TypicalBH
