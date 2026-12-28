import APSS_TheoremACrossAggregate

open scoped BigOperators
namespace APSS
noncomputable section
set_option maxHeartbeats 1600000

theorem cross_dualTest_triangle {m n : ℕ} {s : ℝ} (hs : 1 ≤ s)
    (A B : Fin m → Fin n → ℝ) (y : Fin m → ℝ) :
    matrixDualTest s (fun i j => A i j+B i j) y ≤ matrixDualTest s A y+matrixDualTest s B y := by
  let f : Fin n → ℝ := fun j => (∑ i, (y i*A i j)^2)^(1/2:ℝ)
  let g : Fin n → ℝ := fun j => (∑ i, (y i*B i j)^2)^(1/2:ℝ)
  let h : Fin n → ℝ := fun j => (∑ i, (y i*(A i j+B i j))^2)^(1/2:ℝ)
  have hfg (j : Fin n) : h j ≤ f j+g j := by
    have H := Real.Lp_add_le (f := fun i => y i*A i j) (g := fun i => y i*B i j) Finset.univ (p := (2:ℝ)) (by norm_num)
    simp_rw [← mul_add, Real.rpow_two,sq_abs] at H
    exact H
  have hf (j : Fin n) : 0 ≤ f j := by dsimp [f]; positivity
  have hg (j : Fin n) : 0 ≤ g j := by dsimp [g]; positivity
  have hh (j : Fin n) : 0 ≤ h j := by dsimp [h]; positivity
  have hs0 : 0 < s := by linarith
  have H := Real.Lp_add_le_of_nonneg (f := f) (g := g) Finset.univ hs (fun j _ => hf j) (fun j _ => hg j)
  have HM := Real.rpow_le_rpow (by positivity : 0 ≤ ∑ j, h j^s)
    (Finset.sum_le_sum fun j _ => Real.rpow_le_rpow (hh j) (hfg j) hs0.le)
    (by positivity : 0 ≤ 1/s)
  have H' := HM.trans H
  dsimp only [f,g,h] at H'
  simp_rw [← Real.rpow_mul (by positivity : 0 ≤ ∑ i, (y i*A i _ )^2)] at H' -- use explicit rewrites below
  simpa only [matrixDualTest,← Real.rpow_mul (by positivity : 0 ≤ ∑ i, (y i*B i _)^2),
    ← Real.rpow_mul (by positivity : 0 ≤ ∑ i, (y i*(A i _+B i _))^2),show (1/2:ℝ)*s=s/2 by ring] using H'

/-- Triangle inequality for the dual square-function norm. -/
theorem cross_dualSup_triangle {m n : ℕ} {s t : ℝ} (hs : 1 ≤ s) (ht : 0 < t)
    (A B : Fin m → Fin n → ℝ) :
    matrixDualSup s t (fun i j => A i j+B i j) ≤ matrixDualSup s t A+matrixDualSup s t B := by
  have hs0 : 0 < s := by linarith
  letI : Nonempty (MatrixTestBall m t) := ⟨matrixTestZero m t ht⟩
  unfold matrixDualSup
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨y,rfl⟩
  exact (cross_dualTest_triangle hs A B y.val).trans
    (add_le_add (le_csSup (matrixDualSup_bdd hs0 ht A) (Set.mem_range_self y))
      (le_csSup (matrixDualSup_bdd hs0 ht B) (Set.mem_range_self y)))

#print axioms cross_dualTest_triangle
#print axioms cross_dualSup_triangle
end
end APSS
