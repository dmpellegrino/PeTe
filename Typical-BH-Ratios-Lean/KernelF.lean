import SupportF
import Moments
namespace TypicalBH
open Torus Moments

theorem kernelF {m n : ℕ} (x : T (m*n)) :
    Q (supportF m n) x = ∏ i : Fin m, ∑ j : Fin n, (x (finProdFinEquiv (i,j)) : ℂ) := by
  unfold Q
  rw [← Equiv.sum_comp (equivF m n), Fintype.prod_sum (κ := fun _ : Fin m => Fin n)]
  apply Finset.sum_congr rfl
  intro s _
  simp only [equivF_val]
  exact monomialF s (fun j => (x j : ℂ))

theorem kernelNormF {m n : ℕ} (x : T (m*n)) :
    ‖Q (supportF m n) x‖ / ((supportF m n).card : ℝ) =
      ∏ i : Fin m, (‖∑ j : Fin n, (x (finProdFinEquiv (i,j)) : ℂ)‖ / (n : ℝ)) := by
  rw [kernelF, cardF, norm_prod, Finset.prod_div_distrib]
  simp
#print axioms kernelF
#print axioms kernelNormF
end TypicalBH
