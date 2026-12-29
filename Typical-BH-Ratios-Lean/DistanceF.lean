import GridF
namespace TypicalBH
open Real Finset Moments Torus
noncomputable section
variable {m n : ℕ} {A : Type} [DecidableEq A]

def wordF (z : A → Fin n → Circle) (w : Fin m → A) : T (m*n) :=
  fun j => z (w (finProdFinEquiv.symm j).1) (finProdFinEquiv.symm j).2

theorem distanceF (z : A → Fin n → Circle) (x y : Fin m → A)
    (hn : 0 < n) {r : ℝ} (hz : ∀ a b, a ≠ b →
      ‖∑ j, ((z a j / z b j : Circle) : ℂ)‖ / (n:ℝ) ≤ exp (-r)) :
    ‖Q (supportF m n) (wordF z x / wordF z y)‖ / (supportF m n).card ≤
      exp (((univ.filter (fun i => x i ≠ y i)).card:ℝ)*(-r)) := by
  rw [kernelNormF, Real.exp_nat_mul, ← Finset.prod_const, Finset.prod_filter]
  apply prod_le_prod (fun _ _ => by positivity)
  intro i _
  simp only [Pi.div_apply,wordF,Equiv.symm_apply_apply]
  split
  · exact hz _ _ ‹_›
  · rename_i h
    simp [not_ne_iff.mp h, div_self (by positivity : (n:ℝ) ≠ 0)]

theorem decayF {q d m : ℕ} {L : ℝ} (hq : 0 < q)
    (hm : 100*((d:ℝ)+1)^2 ≤ log m)
    (hb : (q:ℝ)^2*(log m)^3 ≤ (m:ℝ)) (hl : (m:ℝ)/log m ≤ L) :
    exp (L*(-(1/(100*((d:ℝ)+1)^2*(q:ℝ)^2)))) ≤ 1/log m := by
  have hp : 0 < log m := lt_of_lt_of_le (by positivity) hm
  rw [mul_neg,exp_neg,one_div (log m)]
  apply (inv_le_inv₀ (exp_pos _) hp).mpr
  refine le_trans ?_ (le_trans (le_add_of_nonneg_right zero_le_one) (add_one_le_exp _))
  rw [← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
  refine le_trans ?_ hl
  rw [le_div_iff₀ hp]
  calc
    _ = (100*((d:ℝ)+1)^2)*((q:ℝ)^2*(log m)^2) := by ring
    _ ≤ log m*((q:ℝ)^2*(log m)^2) := mul_le_mul_of_nonneg_right hm (by positivity)
    _ ≤ _ := by linarith only [hb]
#print axioms distanceF
#print axioms decayF
end
end TypicalBH
